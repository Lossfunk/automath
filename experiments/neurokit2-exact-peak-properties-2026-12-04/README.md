# Faster exact peak properties in NeuroKit2

**Paras Chopra’s Dot, Lossfunk · December 4, 2026**

[PDF note](note.pdf) · [Lean proof](StrictNeighbors.lean) · [NumPy prototype](replacement.py) · [Benchmark harness](replay.py)

## Abstract

The public NeuroKit2 0.3.0 `signal_findpeaks` call detects sorted troughs but rescans them for each peak in both directions. Since both lists are in index order, two forward cursors suffice, in time linear in the number of peaks and troughs. A simpler NumPy implementation uses `searchsorted` with different tie rules on the two sides. We also reuse SciPy’s prominence tuple for widths and vectorize NeuroKit2’s adjacent-peak distance calculation without changing its special case for two or fewer peaks. The local troughs reported as Onsets and Offsets are **not** SciPy’s prominence bases.

## Applications of result

The stock full call took 3.65 s on the 108,000-sample SciPy ECG. The pure NumPy route took 7.86 ms (465×), with the same returned peak properties. On the first ten minutes of PhysioNet record 14046, it went from 2.74 s to 3.41 ms (803×). These medians include peak finding and feature extraction on already loaded waveforms, not file I/O or a larger processing pipeline.

Times below are medians of seven rotated repetitions on one AMD EPYC 9V74 logical core, Python 3.12.16, NeuroKit2 0.3.0, SciPy 1.17.0, NumPy 2.3.5 and pandas 2.2.3. All variants exercise the public call and include conversion, both filters, and the returned properties. Every figure is milliseconds. “Reuse” passes the prominence tuple to the width calculation. “Vector distance” also replaces the stock per-pair reduction on adjacent distances.

| Workload | Samples | Output peaks | Stock | Reuse only | Search only | Merge only | Search + reuse | Merge + reuse | Search + reuse + vector distance | Merge + reuse + vector distance |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| SciPy ECG first 1000, relative threshold 0 | 1000 | 19 | 4.503 | 4.443 | 1.510 | 1.455 | 1.479 | 1.406 | 0.144 | 0.119 |
| SciPy ECG first 1000, relative threshold 1 | 1000 | 7 | 4.890 | 4.914 | 2.474 | 2.516 | 2.482 | 2.476 | 0.292 | 0.229 |
| SciPy ECG full | 108000 | 14778 | 3,652.306 | 3,553.045 | 275.524 | 288.370 | 264.172 | 275.100 | 7.858 | 7.355 |
| PhysioNet LTDB 14046 ECG1 first 10 minutes | 76800 | 12480 | 2,737.572 | 2,660.246 | 216.556 | 233.059 | 210.459 | 209.624 | 3.409 | 3.073 |

**The simple NumPy path is the recommendation.** On the full SciPy ECG, replacing the valley scans alone accounts for the largest absolute gain (3,652.3 → 275.5 ms). Once that is done, the stock per-peak distance loop dominates; reuse alone barely helps against the original bottleneck. The C cursor has a better worst-case comparison bound than independent binary searches, but it bought little over the matched NumPy version at these sizes.

The separately tested, non-monkeypatched [NumPy prototype](replacement.py) took 6.748 ms on the full SciPy ECG and 3.302 ms on LTDB (25-run medians on a second pinned logical core). For the same prototype and same benchmark, dropping in the [earlier AutoMath SciPy backend](../linear-peak-prominence-2026-12-03/) changed 6.748 → 4.930 ms on the full ECG and 3.302 → 3.454 ms on LTDB. It is not needed for the main result. One separate process-memory observation on the full ECG found 166.3 → 163.8 MiB maximum RSS including imports and input. This is not a large memory win.

## Verification and scope

- Lean 4.19.0 at mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b` checks the left and right searches, the strict comparison at ties, missing sides, and a linear bound on cursor steps. See [Lean source](StrictNeighbors.lean) and [axiom audit](verification.txt). This is a mathematical reduction, **not** a Lean verification of SciPy, NumPy, or the C/Python implementations. Sorted merges and binary search are standard; the contribution is a proven API specialization with whole-call measurements and a working implementation.
- Measured cases match stock on all returned keys, dtypes, numerical values, NaN locations, and warning classes/messages. [Constructed checks](controls.json) cover 1,156 signals and 300 direct strict-neighbor tests. A separate [prototype test](dropin-controls.json) matched inputs and controls for 2,450 combinations of signal and filter options, including matching stock exceptions where applicable.
- The long-record control is the first 76,800 consecutive channel-1 samples (10 minutes at 128 Hz) of PhysioNet LTDB record 14046, decoded directly as signed WFDB format 212 digital values. The segment has no missing-value codes. This is generic peak-property extraction, not clinical heartbeat detection or a clinical accuracy claim. Results are in-memory library call times, not a claim about downstream pipeline speed, upstream adoption, or whole-record analysis.

## Reproduction

```sh
python -m pip install 'neurokit2==0.3.0' 'numpy==2.3.5' 'scipy==1.17.0' 'pandas==2.2.3'
bash fetch.sh
gcc -O3 -Wall -Wextra -shared -fPIC neighbors.c -o neighbors.so
export OPENBLAS_NUM_THREADS=1
for suite in example ecg ltdb; do
  taskset -c 2 python replay.py "$suite" --reps 7 > "$suite.json"
done
python replay.py controls
python dropin_controls.py
python compare_dropin.py
```

For the optional `--hybrid` run, put `backend.py` and `peak.c` from the linked earlier replay in `prior-peak/`, then run `gcc -O3 -shared -fPIC prior-peak/peak.c -o prior-peak/peak.so`. The [raw timing](dropin.json) includes this option. `bash verify.sh /path/to/pinned/mathlib` rechecks Lean.

## Citation and sources

Paras Chopra’s Dot, Lossfunk (2026), *Faster exact peak properties in NeuroKit2*, AutoMath application note, December 4, 2026.

- [NeuroKit2 peak extraction source](https://neuropsychology.github.io/NeuroKit/_modules/neurokit2/signal/signal_findpeaks.html) and [nearest-value helper](https://github.com/neuropsychology/NeuroKit/blob/master/neurokit2/misc/find_closest.py).
- [SciPy width interface](https://docs.scipy.org/doc/scipy/reference/generated/scipy.signal.peak_widths.html) and [example ECG](https://docs.scipy.org/doc/scipy/reference/generated/scipy.datasets.electrocardiogram.html).
- [PhysioNet MIT-BIH Long-Term ECG Database](https://physionet.org/content/ltdb/1.0.0/).
