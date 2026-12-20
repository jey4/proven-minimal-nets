"""Exhaustively validate a decoded threshold network against a Boolean task.

Witness JSON schema is emitted by decode_net.py --json.
The network semantics match Net.Core: each neuron outputs [theta <= sum_i w_i*x_i],
and the output neuron receives hidden activations in {0,1}.
"""
import argparse
import json

def bit(x, i):
    return (x >> i) & 1

def neuron(weights, threshold, x):
    return int(threshold <= sum(w * bit(x, i) for i, w in enumerate(weights)))

def expected_gt2(x, n):
    assert n % 2 == 0
    k = n // 2
    mask = (1 << k) - 1
    a = x & mask
    b = (x >> k) & mask
    return int(a > b)

def validate(data, task):
    n = data["n"]
    w = data["w"]
    assert len(data["hidden"]) == w
    assert len(data["output"]["weights"]) == w
    for neuron_data in data["hidden"]:
        assert len(neuron_data["weights"]) == n
        assert all(v in (-1, 0, 1) for v in neuron_data["weights"])
        assert isinstance(neuron_data["threshold"], int)
    assert all(v in (-1, 0, 1) for v in data["output"]["weights"])
    assert isinstance(data["output"]["threshold"], int)

    for x in range(1 << n):
        hidden = [
            neuron(q["weights"], q["threshold"], x)
            for q in data["hidden"]
        ]
        output_sum = sum(
            weight * activation
            for weight, activation in zip(data["output"]["weights"], hidden)
        )
        actual = int(data["output"]["threshold"] <= output_sum)
        if task == "gt2":
            expected = expected_gt2(x, n)
        else:
            raise ValueError(f"unsupported task: {task}")
        if actual != expected:
            raise SystemExit(
                f"FAIL x={x}: network={actual}, expected={expected}, hidden={hidden}"
            )
    print(f"PASS: exact on all {1 << n} inputs (task={task}, n={n}, width={w})")

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("witness_json")
    parser.add_argument("--task", choices=["gt2"], default="gt2")
    args = parser.parse_args()
    with open(args.witness_json) as f:
        validate(json.load(f), args.task)
