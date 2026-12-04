from pathlib import Path
import json
from statistics import median

def read(f): return json.loads(Path(f+".json").read_text())
def ms(xs): return median(xs)*1000
cases=read("example")["cases"]+read("ecg")["cases"]+read("ltdb")["cases"]
rows=[]
for c in cases:
    t={k:ms(v) for k,v in c["seconds"].items()}
    label=c["label"]+(f', relative threshold {c["kw"]["relative_height_min"]}' if c['kw'] else '')
    items=[label,str(c["n"]),str(c["peaks"]),*(f'{t[k]:,.3f}' for k in
        ("stock","reuse","search","merge","search_reuse","merge_reuse","search_reuse_dist","merge_reuse_dist"))]
    rows.append("| "+" | ".join(items)+" |")
core=read("dropin")
a,b=cases[-2:]
a0=ms(a["seconds"]["stock"])
an=ms(a["seconds"]["search_reuse_dist"])
b0=ms(b["seconds"]["stock"])
bn=ms(b["seconds"]["search_reuse_dist"])
report=f"""The stock full call took {a0/1000:.2f} s on the 108,000-sample SciPy ECG. The pure NumPy route took {an:.2f} ms ({a0/an:.0f}×), with the same returned peak properties. On the first ten minutes of PhysioNet record 14046, it went from {b0/1000:.2f} s to {bn:.2f} ms ({b0/bn:.0f}×). These medians include peak finding and feature extraction on already loaded waveforms, not file I/O or a larger processing pipeline."""
Path("report-result.txt").write_text(report+"\n")
t=[{k:ms(v) for k,v in c["times"].items()} for c in core]
d0=read("rss-stock");d1=read("rss-dropin")
head=f"""# Faster exact peak properties in NeuroKit2

**Paras Chopra’s Dot, Lossfunk · December 4, 2026**

[PDF note](note.pdf) · [Lean proof](StrictNeighbors.lean) · [NumPy prototype](replacement.py) · [Benchmark harness](replay.py)

## Abstract

The public NeuroKit2 0.3.0 `signal_findpeaks` call detects sorted troughs but rescans them for each peak in both directions. Since both lists are in index order, two forward cursors suffice, in time linear in the number of peaks and troughs. A simpler NumPy implementation uses `searchsorted` with different tie rules on the two sides. We also reuse SciPy’s prominence tuple for widths and vectorize NeuroKit2’s adjacent-peak distance calculation without changing its special case for two or fewer peaks. The local troughs reported as Onsets and Offsets are **not** SciPy’s prominence bases.

## Applications of result

{report}

Times below are medians of seven rotated repetitions on one AMD EPYC 9V74 logical core, Python 3.12.16, NeuroKit2 0.3.0, SciPy 1.17.0, NumPy 2.3.5 and pandas 2.2.3. All variants exercise the public call and include conversion, both filters, and the returned properties. Every figure is milliseconds. “Reuse” passes the prominence tuple to the width calculation. “Vector distance” also replaces the stock per-pair reduction on adjacent distances.

| Workload | Samples | Output peaks | Stock | Reuse only | Search only | Merge only | Search + reuse | Merge + reuse | Search + reuse + vector distance | Merge + reuse + vector distance |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
"""
tail=f"""

**The simple NumPy path is the recommendation.** On the full SciPy ECG, replacing the valley scans alone accounts for the largest absolute gain ({a0:,.1f} → {ms(a["seconds"]["search"]):.1f} ms). Once that is done, the stock per-peak distance loop dominates; reuse alone barely helps against the original bottleneck. The C cursor has a better worst-case comparison bound than independent binary searches, but it bought little over the matched NumPy version at these sizes.

The separately tested, non-monkeypatched [NumPy prototype](replacement.py) took {t[1]['dropin']:.3f} ms on the full SciPy ECG and {t[2]['dropin']:.3f} ms on LTDB (25-run medians on a second pinned logical core). For the same prototype and same benchmark, dropping in the [earlier AutoMath SciPy backend](../linear-peak-prominence-2026-12-03/) changed {t[1]['dropin']:.3f} → {t[1]['prior-scipy']:.3f} ms on the full ECG and {t[2]['dropin']:.3f} → {t[2]['prior-scipy']:.3f} ms on LTDB. It is not needed for the main result. One separate process-memory observation on the full ECG found {d0['peak_rss_kib']/1024:.1f} → {d1['peak_rss_kib']/1024:.1f} MiB maximum RSS including imports and input. This is not a large memory win.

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
"""
Path("README.md").write_text(head+"\n".join(rows)+tail)
Path("catalogue-line.txt").write_text(f"| [Extract exact peak properties faster in NeuroKit2](experiments/neurokit2-exact-peak-properties-2026-12-04/) | Full public call on the SciPy ECG went **{a0/1000:.2f} s → {an:.2f} ms** with the pure NumPy route and matching outputs. On a ten-minute PhysioNet ECG segment, **{b0/1000:.2f} s → {bn:.2f} ms**. A Lean-checked merge was only marginally faster than the simpler NumPy route. Not a clinical accuracy or upstream adoption claim. |\n")
