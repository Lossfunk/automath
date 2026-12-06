#!/bin/sh
set -eu
base=https://raw.githubusercontent.com/cupy/cupy/24ad40ff38d9407d856666f0eb9cf8d6700664b9/cupyx/scipy/signal
curl -fsSL "$base/_signaltools.py" -o cupy_signaltools.py
curl -fsSL "$base/_signaltools_core.py" -o cupy_signaltools_core.py
curl -fsSL https://raw.githubusercontent.com/cmusphinx/pocketsphinx/f20ff1b7a5db64c5e892a798479e20df86e79a35/test/data/goforward.raw -o goforward.raw
test "$(git hash-object goforward.raw)" = 350b76a92902e0580728fe675ee50753a383ffae
