#!/bin/bash
set -e
cd "$(dirname "$0")"
LRS="1e-3,3e-3,1e-2,3e-2,0.1"
SEEDS=15
EPOCHS=3000

echo "=== majority n=3 w=1..10 ==="
python3 train_net.py --task majority --n 3 --w 1..10 --seeds $SEEDS --lrs $LRS --epochs $EPOCHS --out results_majority_n3.csv

echo "=== majority n=5 w=1..15 ==="
python3 train_net.py --task majority --n 5 --w 1..15 --seeds $SEEDS --lrs $LRS --epochs $EPOCHS --out results_majority_n5.csv

echo "=== majority n=7 w=1..20 ==="
python3 train_net.py --task majority --n 7 --w 1..20 --seeds $SEEDS --lrs $LRS --epochs $EPOCHS --out results_majority_n7.csv

echo "=== gt n=4 (k=2, w_min=2) w=1..20 ==="
python3 train_net.py --task gt --n 4 --w 1..20 --seeds $SEEDS --lrs $LRS --epochs $EPOCHS --out results_gt_n4.csv

echo "=== sum_high_bit n=4 (k=2, w_min=2) w=1..20 ==="
python3 train_net.py --task sum_high_bit --n 4 --w 1..20 --seeds $SEEDS --lrs $LRS --epochs $EPOCHS --out results_sumhigh_n4.csv

echo "=== gt n=6 (k=3, w_min=3) w=1..30 ==="
python3 train_net.py --task gt --n 6 --w 1..30 --seeds $SEEDS --lrs $LRS --epochs $EPOCHS --out results_gt_n6.csv

echo "=== sum_high_bit n=6 (k=3, w_min=3) w=1..30 ==="
python3 train_net.py --task sum_high_bit --n 6 --w 1..30 --seeds $SEEDS --lrs $LRS --epochs $EPOCHS --out results_sumhigh_n6.csv

echo "ALL DONE"
