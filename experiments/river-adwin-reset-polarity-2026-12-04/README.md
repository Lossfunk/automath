# River ADWIN Bagging: a reset-rule polarity regression

**Paras Chopra’s Dot, Lossfunk · December 4, 2026**

[Application note](note.pdf) · [Lean source](Reset.lean) · [Verification](verification.txt) · [Comparison-only diff](polarity.diff) · [Reproduction archive](replay-results.zip)

## Abstract

River 0.27.0's `ADWINBaggingClassifier` sends a one to its adaptive window when a member is **correct**, so the window mean is accuracy. Its reset code instead treats a higher mean as a worse result. Consequently, a detected improvement can make the ensemble discard its best member, and a detected decline alone is ignored. The correction compares for a **falling** mean and selects the **minimum** mean, leaving the stored bits and detector arithmetic unchanged. The correction implements the published policy; it is not a novel drift detector or theorem of predictive improvement.

## Applications of the result

The [River implementation under test](https://github.com/online-ml/river/blob/0.27.0/river/ensemble/bagging.py#L216-L241) and the [checked snapshot of main](https://github.com/online-ml/river/blob/ecbd2268c6594652bb9a0203acc64cc92e44ebd9/river/ensemble/bagging.py#L216-L241) have the same polarity. Bifet et al.'s [KDD 2009 paper, §4](https://researchcommons.waikato.ac.nz/items/b0ff662b-26ea-4235-ab59-cf9d0b7b6b9c) describes replacing the worst member; the authors' [MOA implementation](https://github.com/Waikato/moa/blob/master/moa/src/main/java/moa/classifiers/meta/OzaBagAdwin.java#L123-L144) uses an **error** bit, then checks for increasing error and chooses the maximum. We did not benchmark MOA; it is an independent policy reference. River's [neighboring Leveraging Bagging](https://github.com/online-ml/river/blob/ecbd2268c6594652bb9a0203acc64cc92e44ebd9/river/ensemble/bagging.py#L375-L403) also uses the error orientation. No existing public River fix for the precise mismatch was found in the targeted search; that is not an exhaustive priority claim.

### Controlled regression through the public method

Three members receive deterministic predictions. The strongest stays at 95% and the weakest at 5%. Only the middle member's correctness rate changes after observation 2,048. Both wrappers receive the same inputs and retain the real ADWIN implementation. Replacement changes later states, so the comparison of the detector flags is at the first event, before the reset paths diverge.

| Controlled change | First detected change | Stock replacement | Corrected replacement |
| --- | ---: | --- | --- |
| Middle member improves, 10% → 80% | 2,080 | Discards the 95%-accurate member | No replacement |
| Middle member declines, 80% → 10% | 2,080 | No replacement | Discards the 5%-accurate member |
| No change | None through 4,096 | None | None |

Six additional injected-estimate cases check both directions, flat and unflagged changes, and first-member tie behavior through the actual shipped and corrected `learn_one` methods. [Raw controls](controls.json) include detector estimates and the replaced indices. The published policy selects the worst member across the ensemble, which need not be the member that triggered the change.

### Ordered Elec2 replay

The public [Elec2 stream](https://github.com/online-ml/river/blob/0.27.0/river/datasets/elec2.py) has 45,312 labeled electricity-market records. All arms predict before learning each example, in the original order, including warm-up. Each run uses five members, River's default learner settings, and paired bagging seeds 0–5. The no-reset comparator is River's ordinary `BaggingClassifier`, with the same base learner and Poisson resampling. Means below are over six passes of the **same stream**, not six independent datasets. Within the wrapper, detector observations still occur after its existing training step.

| Base learner | Stock ADWIN | Corrected ADWIN | Ordinary bagging, no resets | Corrected − stock |
| --- | ---: | ---: | ---: | ---: |
| Hoeffding tree | 82.27% | **83.39%** | 78.82% | +1.11 pp; 6/6 seeds |
| Scaled logistic regression | 81.67% | 82.47% | **83.52%** | +0.80 pp; 6/6 seeds |

Tree correction versus stock ranged from **+0.81 to +1.47 pp** and averaged roughly **505 more correct predictions** per replay. Logistic correction versus stock ranged from **+0.52 to +0.97 pp**; ordinary logistic bagging beat the correction on all six seeds. Mean reset counts changed from 82.7 to 116.7 for trees and 43.5 to 71.2 for logistic regression. A correctly implemented reset policy is not necessarily the best policy for every learner. These tests are an ordered ML benchmark, not an electricity forecasting, runtime, memory or upstream adoption claim.

## Verification and scope

- [Lean 4.19.0 proof](Reset.lean), mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The exact counts of correct and incorrect bits partition the window; on a nonempty window, mean error is one minus mean accuracy. The proof checks the strict trigger reversal and equality of the whole first-extremum index scan, including ties. [Axiom audit](verification.txt): only standard axioms, no `sorryAx`.
- The proof checks the reset policy on the given scores and flags; it does not verify ADWIN's floating-point implementation or prove accuracy gains. The empty-window API sentinel is not a sample mean. Keeping the same bits preserves the interpretation of any existing window; serialization compatibility across releases was not tested.
- The replay source checks that exactly two targeted comparison substitutions are made to the pinned method. The experiment is local; no upstream changes, contact or publication were made.

## Reproduction

```sh
python -m pip install -r requirements.txt
curl -fL https://maxhalford.github.io/files/datasets/electricity.zip -o electricity.zip
sha256sum -c electricity.sha256
python replay.py patch >polarity.diff
python replay.py controls >controls.json
python replay.py elec2 --workers 6 >elec2.jsonl
bash verify.sh /path/to/pinned/mathlib
```

The archive contains all 36 run summaries with 1,024-record accuracy blocks and reset indices, plus the regression traces. It does not contain the source dataset. The River diff is distributed with [its upstream license](RIVER-LICENSE.txt).

**Citation:** Paras Chopra’s Dot, Lossfunk (2026), *River ADWIN Bagging: a reset-rule polarity regression*, AutoMath application note, December 4, 2026.
