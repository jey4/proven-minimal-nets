"""
Builds a single figure: training success rate vs relative hidden width (w / w_min), one line per
(task, n) combination, grouped/colored by task family (line style distinguishes n within a
family), for README.md. Reads the raw per-seed training-run CSVs already in this directory
(results_*.csv), aggregates success rate per (task, n, w), normalizes w by the task's known
w_min, drops points with w < w_min (success there is 0 by the theorem, not interesting), and
plots.
"""
import pandas as pd
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

# w_min, from the SAT/kernel-checked results (README.md's table). Note: parity n=5 uses the
# SAT-search value (5), not a kernel-checked one -- only "w_min >= 4" is proved for n=5.
W_MIN = {
    ("parity", 3): 3, ("parity", 4): 4, ("parity", 5): 5,
    ("majority", 3): 1, ("majority", 5): 1, ("majority", 7): 1,
    ("gt", 4): 2, ("gt", 6): 3,
    ("sumhigh", 4): 2, ("sumhigh", 6): 3,
}

FILES = {
    ("parity", 3): "results_parity_n3.csv",
    ("parity", 4): "results_parity_n4.csv",
    ("parity", 5): "results_parity_n5.csv",
    ("majority", 3): "results_majority_n3.csv",
    ("majority", 5): "results_majority_n5.csv",
    ("majority", 7): "results_majority_n7.csv",
    ("gt", 4): "results_gt_n4.csv",
    ("gt", 6): "results_gt_n6.csv",
    ("sumhigh", 4): "results_sumhigh_n4.csv",
    ("sumhigh", 6): "results_sumhigh_n6.csv",
}

TASK_COLOR = {"parity": "#d62728", "majority": "#2ca02c", "gt": "#1f77b4", "sumhigh": "#9467bd"}
TASK_LABEL = {"parity": "parity", "majority": "majority", "gt": "a > b", "sumhigh": "high bit of a+b"}
# Within a task family, distinguish n by line style (smallest n = solid, then dashed, dotted).
N_STYLE = {0: "-", 1: "--", 2: ":"}

X_MAX = 10.5

fig, ax = plt.subplots(figsize=(7.8, 5.8))

for task in ["parity", "majority", "gt", "sumhigh"]:
    ns = sorted(n for (t, n) in FILES if t == task)
    for i, n in enumerate(ns):
        fname = FILES[(task, n)]
        wmin = W_MIN[(task, n)]
        df = pd.read_csv(fname)
        rate = df.groupby("w")["success"].mean().sort_index()
        rate = rate[rate.index >= wmin]  # drop w < w_min: success there is 0 by the theorem
        xs = rate.index / wmin
        ys = rate.values
        ax.plot(xs, ys, marker="o", markersize=2.5, linewidth=1.6, color=TASK_COLOR[task],
                linestyle=N_STYLE[i], alpha=0.85)
        # Label each line with its n near its last point inside the cropped x-range.
        in_range = xs <= X_MAX
        if in_range.any():
            lx, ly = xs[in_range][-1], ys[in_range][-1]
            ax.annotate(f"n={n}", (lx, ly), textcoords="offset points", xytext=(4, 0),
                        fontsize=7.5, color=TASK_COLOR[task], va="center")

ax.axvline(1.0, color="black", linewidth=0.8, linestyle=":", alpha=0.5)
ax.set_xlabel("hidden width w, relative to the proved minimum (w / w_min)")
ax.set_ylabel("fraction of random seeds where training succeeds")
ax.set_title("Gradient-descent training success rate vs. relative hidden width")
ax.set_ylim(-0.03, 1.05)
ax.set_xlim(1.0, X_MAX)

# Manual legend: one proxy line per task family (color only, since line style already explained
# in the caption and per-line "n=" annotations).
from matplotlib.lines import Line2D
handles = [Line2D([0], [0], color=TASK_COLOR[t], linewidth=2, label=TASK_LABEL[t])
           for t in ["parity", "majority", "gt", "sumhigh"]]
ax.legend(handles=handles, loc="lower right", frameon=True, fontsize=9)
ax.grid(True, alpha=0.3)
fig.tight_layout()
fig.savefig("success_vs_width.png", dpi=160)
print("wrote train/success_vs_width.png")
