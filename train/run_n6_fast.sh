#!/bin/bash
set -e
cd "$(dirname "$0")"
LRS="1e-3,3e-3,1e-2,3e-2,0.1"
SEEDS=10
EPOCHS=1500

echo "=== gt n=6 (k=3, w_min=3) w=1..15 ==="
python3 train_net.py --task gt --n 6 --w 1..15 --seeds $SEEDS --lrs $LRS --epochs $EPOCHS --out results_gt_n6.csv

echo "=== sum_high_bit n=6 (k=3, w_min=3) w=1..15 ==="
python3 train_net.py --task sum_high_bit --n 6 --w 1..15 --seeds $SEEDS --lrs $LRS --epochs $EPOCHS --out results_sumhigh_n6.csv

echo "ALL DONE"
