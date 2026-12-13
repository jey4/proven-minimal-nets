import sys
sys.path.insert(0, ".")
from train_net import train_once, prune_net, make_dataset, TASKS

import torch

# (task, n, w_min, w_train, lr, seeds to try)
specs = [
    ("majority", 3, 1, 10, 0.05),
    ("majority", 5, 1, 10, 0.05),
    ("majority", 7, 1, 10, 0.05),
    ("gt", 4, 2, 20, 0.05),
    ("sum_high_bit", 4, 2, 20, 0.05),
    ("gt", 6, 3, 30, 0.05),
    ("sum_high_bit", 6, 3, 30, 0.05),
]

for task, n, wmin, wtrain, lr in specs:
    X, y = make_dataset(task, n)
    best = None
    for seed in range(20):
        success, success_epoch, net = train_once(task, n, wtrain, lr, seed, epochs=3000, delta=0.5)
        if success:
            keep = prune_net(net, X, y)
            pruned_w = len(keep)
            print(f"{task:14s} n={n} w_min={wmin} w_train={wtrain} seed={seed}: "
                  f"pruned to w={pruned_w} (keep idx {keep})")
            if best is None or pruned_w < best:
                best = pruned_w
            if pruned_w <= wmin:
                break
    print(f"  => {task} n={n}: best pruned width = {best} (w_min = {wmin})\n")
