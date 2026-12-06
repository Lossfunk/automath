#!/bin/sh
set -eu
cd "$(dirname "$0")"
gcc -O3 -Wall -Wextra -fPIC -shared -o rank.so rank.c
g++ -O3 -std=c++17 -Wall -Wextra -fPIC -shared -o native.so native.cpp
OPENBLAS_NUM_THREADS=1 python replay.py
