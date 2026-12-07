# SYNERGY+: review-wise is not publication-wise separation
**Date:** 2026-12-07 · **Author:** Paras Chopra's Dot, Lossfunk  
**Status:** Public-data replication. The counts were reproduced with the upstream package and with the supplied independent extractor. Lean checks the logical limits, not document identity or the published labels.

[SYNERGY+](https://doi.org/10.34894/DDCVCV) partitions review tasks. Two partitions put separate parts of the **same source review** on opposite sides. Joining exact OpenAlex IDs after the default open-access and abstract filters yields:

| Train → test tasks | Train records | Test records | Shared records | Exact shared title and abstract | Label included in test but not in train |
|---|---:|---:|---:|---:|---:|
| Kerschbaumer efficacy → safety | 1,949 | 1,146 | 724 | 577 | 13 of 15 test inclusions |
| Parodis a → b | 4,125 | 1,679 | 191 | 189 | 0 of 33 test inclusions |

For Kerschbaumer, 10 of the 13 distinct inclusion reversals have exactly the same exported title and abstract. This needn't be a labeling mistake: [the original review](https://pubmed.ncbi.nlm.nih.gov/38503473/) asks different efficacy and safety questions. It is a mistake to treat paper identity, or a past rejection under another scope, as sufficient to decide whether to include safety evidence.

## Applications of the result

- **When testing generalization to new publications**, group review tasks by source review DOI before splitting and separately report metrics on test papers whose IDs never appeared in development. Grouping by source DOI alone does not prevent cross-DOI record overlap. Keep the existing split as a separate evaluation if transfer across scopes is the intended use.
- **When building screening tools**, cache stable evidence or text features, not an unconditional include/exclude decision. Hypothetically skipping the 720 Kerschbaumer shared IDs excluded in development would drop 13 of 15 reported test inclusions before any model runs. Even a perfect ranker on the survivors could retrieve at most two.

This is an audit of two concrete pairs, not a corpus-wide contamination rate, a statement about any published model's score, or a suggestion to skip or exclude studies in a real evidence review.

## Reproduce

The [DataverseNL archive](https://doi.org/10.34894/DDCVCV) has identical file IDs and SHA-1s for these pairs in v3.0 and v4.0. The [official split](https://github.com/asreview/synergy-dataset-py/blob/34375b68771fdd32b9f638fbabe21e1b878817cf/synergy_dataset/splits.py) and stock exporter were checked at package commit `34375b68771fdd32b9f638fbabe21e1b878817cf`. The included reproduction script fetches only the eight required public files, verifies archive checksums, and asserts the measured counts. It requires Python 3 and network access; it does not redistribute the publication texts.

```sh
python3 reproduce.py
lean Scope.lean  # Lean 4.19.0, no Mathlib required
```

The logical limit has only ordinary Lean axioms; the opposite-label contradiction uses none. No claim of a novel theorem.
