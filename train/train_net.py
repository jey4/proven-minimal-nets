"""
Train 1-hidden-layer ternary-weight ({-1,0,1}), integer-threshold networks to compute
boolean tasks (parity, majority, comparison, high bit of sum, ...) via a straight-through
estimator (STE), and measure the "training vs SAT-minimum width" gap.

Usage:
    python3 train_net.py --task parity --n 3 --w 3,4,...,30 --seeds 100 \
        --lrs 1e-3,3e-3,1e-2 --epochs 5000 --out results_parity3.csv

    # quick sanity check at w = 10n with a few seeds:
    python3 train_net.py --task parity --n 3 --w 30 --seeds 5 --lrs 1e-3,3e-3,1e-2 \
        --epochs 5000 --out /tmp/sanity.csv -v
"""
import argparse
import csv
import time

import torch
import torch.nn as nn


# ---------------------------------------------------------------------------
# Tasks: each is a function  f(x: int, n: int) -> {0,1}, plus a name and an
# input width n. All tasks here are single-output boolean functions of n bits
# (bit i of x is (x >> i) & 1).
# ---------------------------------------------------------------------------

def bits(x: int, n: int):
    return [(x >> i) & 1 for i in range(n)]


def f_parity(x: int, n: int) -> int:
    return sum(bits(x, n)) % 2


def f_majority(x: int, n: int) -> int:
    b = bits(x, n)
    return 1 if sum(b) * 2 > len(b) else 0


def f_gt(x: int, n: int) -> int:
    # n must be even: first half = a (low bits), second half = b (high bits); output a > b.
    assert n % 2 == 0
    k = n // 2
    mask = (1 << k) - 1
    a = x & mask
    b = (x >> k) & mask
    return 1 if a > b else 0


def f_sum_high_bit(x: int, n: int) -> int:
    # n must be even: a = low half, b = high half; output = high bit of (a+b).
    assert n % 2 == 0
    k = n // 2
    mask = (1 << k) - 1
    a = x & mask
    b = (x >> k) & mask
    s = a + b
    return (s >> k) & 1


TASKS = {
    "parity": f_parity,
    "majority": f_majority,
    "gt": f_gt,
    "sum_high_bit": f_sum_high_bit,
}


def make_dataset(task: str, n: int):
    f = TASKS[task]
    xs = list(range(2 ** n))
    X = torch.tensor([bits(x, n) for x in xs], dtype=torch.float32)  # (2^n, n), entries in {0,1}
    X = X * 2 - 1  # map to {-1, +1} for a cleaner linear-threshold formulation
    y = torch.tensor([f(x, n) for x in xs], dtype=torch.float32)  # (2^n,) in {0,1}
    return X, y


# ---------------------------------------------------------------------------
# STE quantization
# ---------------------------------------------------------------------------

def ternary_ste(w: torch.Tensor, delta: float) -> torch.Tensor:
    """Quantize to {-1,0,1} in the forward pass; straight-through (clipped identity) gradient."""
    q = torch.where(w > delta, torch.ones_like(w),
                     torch.where(w < -delta, -torch.ones_like(w), torch.zeros_like(w)))
    return w + (q - w).detach()


def round_ste(t: torch.Tensor) -> torch.Tensor:
    """Round to nearest integer in the forward pass; straight-through identity gradient."""
    r = torch.round(t)
    return t + (r - t).detach()


def step_ste(s: torch.Tensor) -> torch.Tensor:
    """Hard step activation [s >= 0] in the forward pass; STE gradient via hardtanh-like clip."""
    q = (s >= 0).float()
    # straight-through: backward pass sees gradient of a clipped identity (hardtanh(s)) instead
    surrogate = torch.clamp(s, -1.0, 1.0)
    return surrogate + (q - surrogate).detach()


class TernaryNet(nn.Module):
    """n inputs -> w hidden (ternary weights, integer threshold) -> 1 output (ternary weights,
    integer threshold). Activation: hard step on (weighted sum - threshold)."""

    def __init__(self, n: int, w: int, delta: float = 0.5):
        super().__init__()
        self.n, self.w, self.delta = n, w, delta
        self.W1 = nn.Parameter(torch.randn(w, n) * 0.5)
        self.theta1 = nn.Parameter(torch.randn(w) * 0.5)
        self.W2 = nn.Parameter(torch.randn(w) * 0.5)
        self.theta2 = nn.Parameter(torch.randn(()) * 0.5)

    def forward(self, X: torch.Tensor, quantize: bool = True):
        if quantize:
            W1 = ternary_ste(self.W1, self.delta)
            W2 = ternary_ste(self.W2, self.delta)
        else:
            W1 = self.W1
            W2 = self.W2
        theta1 = self.theta1  # thresholds trained as reals, rounded only at hard-eval time
        theta2 = self.theta2

        hidden_pre = X @ W1.t() - theta1  # (B, w)
        hidden = step_ste(hidden_pre)  # in {0,1} values (via STE), float dtype
        hidden_pm = hidden * 2 - 1  # map hidden activations to {-1,+1} for the next layer's sum

        out_pre = hidden_pm @ W2 - theta2  # (B,)
        out = step_ste(out_pre)
        return out

    def hard_eval(self, X: torch.Tensor) -> torch.Tensor:
        """Fully discretized forward pass: ternary weights, integer (rounded) thresholds,
        exact 0/1 step activations. This is what 'success' is measured against."""
        with torch.no_grad():
            W1 = ternary_ste(self.W1, self.delta)
            W2 = ternary_ste(self.W2, self.delta)
            theta1 = torch.round(self.theta1)
            theta2 = torch.round(self.theta2)
            hidden = (X @ W1.t() - theta1 >= 0).float()
            hidden_pm = hidden * 2 - 1
            out = (hidden_pm @ W2 - theta2 >= 0).float()
            return out


def train_once(task: str, n: int, w: int, lr: float, seed: int, epochs: int, delta: float,
                verbose: bool = False):
    torch.manual_seed(seed)
    X, y = make_dataset(task, n)
    net = TernaryNet(n, w, delta=delta)
    opt = torch.optim.Adam(net.parameters(), lr=lr)
    loss_fn = nn.BCEWithLogitsLoss()  # treat the STE step output as if it were a logit-ish signal
    # Use a smooth surrogate loss on the *pre-activation* margins instead, which trains much
    # better than BCE directly on a {0,1}-valued STE output: push the margin away from 0 in the
    # correct direction (hinge-style), both at the hidden and the output layer's output neuron.
    success_epoch = None
    for epoch in range(epochs):
        opt.zero_grad()
        W1 = ternary_ste(net.W1, delta)
        W2 = ternary_ste(net.W2, delta)
        hidden_pre = X @ W1.t() - net.theta1
        hidden = step_ste(hidden_pre)
        hidden_pm = hidden * 2 - 1
        out_pre = hidden_pm @ W2 - net.theta2
        target_pm = y * 2 - 1
        # hinge loss on the output margin (encourages correct sign with margin >= 1)
        loss = torch.clamp(1 - target_pm * out_pre, min=0).mean()
        loss.backward()
        opt.step()

        if epoch % 20 == 0 or epoch == epochs - 1:
            pred = net.hard_eval(X)
            if torch.all(pred == y):
                success_epoch = epoch
                if verbose:
                    print(f"  n={n} w={w} lr={lr} seed={seed}: success at epoch {epoch}")
                break
    final_pred = net.hard_eval(X)
    success = bool(torch.all(final_pred == y).item())
    return success, success_epoch, net


def parse_w_list(s: str, n: int):
    if "," in s:
        return [int(v) for v in s.split(",")]
    if ".." in s:
        lo, hi = s.split("..")
        return list(range(int(lo), int(hi) + 1))
    return [int(s)]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--task", required=True, choices=list(TASKS.keys()))
    ap.add_argument("--n", type=int, required=True)
    ap.add_argument("--w", required=True, help="comma list, or 'lo..hi', or single int")
    ap.add_argument("--seeds", type=int, default=100)
    ap.add_argument("--lrs", default="1e-3,3e-3,1e-2")
    ap.add_argument("--epochs", type=int, default=5000)
    ap.add_argument("--delta", type=float, default=0.5)
    ap.add_argument("--out", required=True)
    ap.add_argument("-v", "--verbose", action="store_true")
    args = ap.parse_args()

    ws = parse_w_list(args.w, args.n)
    lrs = [float(v) for v in args.lrs.split(",")]

    t0 = time.time()
    rows = []
    for w in ws:
        for lr in lrs:
            for seed in range(args.seeds):
                success, success_epoch, net = train_once(
                    args.task, args.n, w, lr, seed, args.epochs, args.delta, args.verbose)
                rows.append(dict(
                    task=args.task, n=args.n, w=w, lr=lr, seed=seed,
                    success=int(success), success_epoch=success_epoch if success_epoch else -1,
                ))
        elapsed = time.time() - t0
        n_success = sum(r["success"] for r in rows if r["w"] == w)
        n_total = sum(1 for r in rows if r["w"] == w)
        print(f"[{elapsed:6.1f}s] n={args.n} w={w}: {n_success}/{n_total} succeeded")

    with open(args.out, "w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=["task", "n", "w", "lr", "seed", "success", "success_epoch"])
        writer.writeheader()
        writer.writerows(rows)
    print(f"Wrote {len(rows)} rows to {args.out}")


if __name__ == "__main__":
    main()


def prune_net(net: "TernaryNet", X: torch.Tensor, y: torch.Tensor):
    """Greedily remove hidden neurons one at a time while the hard-eval stays correct."""
    import copy
    net = copy.deepcopy(net)
    with torch.no_grad():
        keep = list(range(net.w))
        def still_correct(keep_idx):
            sub = TernaryNet(net.n, len(keep_idx), net.delta)
            sub.W1.data = net.W1.data[keep_idx]
            sub.theta1.data = net.theta1.data[keep_idx]
            sub.W2.data = net.W2.data[keep_idx]
            sub.theta2.data = net.theta2.data.clone()
            pred = sub.hard_eval(X)
            return bool(torch.all(pred == y).item())
        changed = True
        while changed and len(keep) > 1:
            changed = False
            for i in list(keep):
                trial = [k for k in keep if k != i]
                if still_correct(trial):
                    keep = trial
                    changed = True
                    break
        return keep
