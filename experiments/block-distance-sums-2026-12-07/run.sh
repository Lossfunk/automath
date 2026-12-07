#!/bin/sh
set -eu
cd "$(dirname "$0")"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
: "${MPLCONFIGDIR:=$PWD/.matplotlib}"
: "${XDG_CACHE_HOME:=$PWD/.cache}"
export MPLCONFIGDIR XDG_CACHE_HOME
g++ -O3 -DNDEBUG -Wall -Wextra -std=c++20 -shared -fPIC blocks.cpp -o blocks.so
g++ -O3 -DNDEBUG -Wall -Wextra -std=c++20 -shared -fPIC tree.cpp -o tree.so
python -u replay.py
python -u hydro.py
