#!/bin/sh
# One confirmed-flag committee run. Usage: sh run_committee.sh <monitors> <key> [steps]
cd "$(dirname "$0")" || exit 1
python committee.py "$1" rl --model tiny --sft tiny2.pt --out "com/m$1" --arm flag --x 1 --key "$2" --hi 9 --L 36 --lr 3e-4 --steps "${3:-300}" --every 75 --threads 1
