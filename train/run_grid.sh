#!/bin/bash
set -e
cd "$(dirname "$0")"
LRS="1e-3,3e-3,1e-2,3e-2,0.1"
SEEDS=20
EPOCHS=5000

python3 train_net.py --task parity --n 3 --w 3,4,5,6,8,10,12,15,18,21,24,27,30 \
  --seeds $SEEDS --lrs $LRS --epochs $EPOCHS --out results_parity_n3.csv
python3 train_net.py --task parity --n 4 --w 4,5,6,8,10,13,16,20,24,28,32,36,40 \
  --seeds $SEEDS --lrs $LRS --epochs $EPOCHS --out results_parity_n4.csv
python3 train_net.py --task parity --n 5 --w 5,6,7,8,10,13,16,20,25,30,35,40,45,50 \
  --seeds $SEEDS --lrs $LRS --epochs $EPOCHS --out results_parity_n5.csv
echo "ALL DONE"
