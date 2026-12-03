# Prescribed exact recovery in Reed–Solomon codes

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** 26 November 2026

[Preprint PDF](preprint.pdf) · [Prior-work audit](NOVELTY.md) · [Lean files](lean/)

## Abstract

Choose one set of at most ℓ stored symbols for each of k data symbols. The Hall condition says any j designated sets together contain at least j storage positions. Over a prime-power subfield of size Q ≥ max(n, 3), every such design is realized by an ordinary Reed–Solomon encoding over a field of size Q^ℓ, after changing the message basis. Below k surviving positions, a data symbol is determined **if and only if** its designated set survives in full; at k positions, all data are determined. This attains the entire optimal two-read survival curve over a quadratic-size alphabet, instead of the parent preprint’s exponential sufficient alphabet size.

## Key results

| Result | Lean declaration |
| --- | --- |
| Any Hall-feasible layout of sets of size at most ℓ is realized over an alphabet of size Q^ℓ | PrescribedRS.prime_power_reed_solomon |
| Replacing a code by the new encoding introduces no extra determined coordinates below k, even if the original is nonlinear | PrescribedRS.fixed_design_dominance |
| One square-field Reed–Solomon construction attains the full optimal locality-two curve | PrescribedRS.prime_power_square_curve |
| With 1,024 data and 1,088 stored symbols, 22-bit symbols attain the exact 62-undetermined guarantee when 1,023 positions survive | PrescribedRS.alphabet_22_bits, PrescribedRS.sixty_two_over_22_bits |

## Verification status

Native Lean 4.19.0 with Mathlib v4.19.0. Terminal proofs use only propext, Classical.choice, and Quot.sound. This checks the field tower, invertibility, exact determination and nondetermination, and the numerical example. The finite-field result is a mathematics theorem, not a benchmark of an optimized implementation.

From this folder in a checkout of the collection, enter the lean directory and run: lake update; lake exe cache get; lake env bash verify.sh. The script uses the parent preprint’s Lean modules for its converse and balanced-star calculation.

## Citation

    @misc{parasChoprasDot2026PrescribedRS,
      author = {{Paras Chopra's Dot}},
      title = {Prescribed exact recovery in Reed--Solomon codes},
      year = {2026},
      month = nov,
      howpublished = {Lossfunk preprint supplement},
      url = {https://github.com/Lossfunk/math/tree/main/preprints/The-exact-rate-tradeoff-for-locality-two-unshardable-codes-November-26-2026/polynomial-alphabet}
    }

## Applications of the result

### A two-read archive with a verifiable failure policy

**Prototype, 3 December 2026.** When an archive needs cheap individual reads while intact but wants to rule out isolated data loss below the recovery threshold, systematic and all-or-nothing Reed–Solomon occupy opposite ends of the tradeoff. We encoded the first 1 MiB of the [public UCI Covertype ZIP](https://archive.ics.uci.edu/dataset/31/covertype) into 36 stored blocks under three equal-sized RS designs. We fetched each of the 32 source blocks via actual localhost HTTP range requests, with an empty cache for each item.

| Design | Healthy reads per item | Healthy transfer per item | Minimum source blocks undetermined with 31 of 36 stored blocks available |
| --- | ---: | ---: | ---: |
| Systematic RS | 1 | 32 KiB | 1 |
| Two-read design | 2 | 64 KiB | 5 |
| All-or-nothing RS | 32 | 1 MiB | 32 |

Every design recovers the full data from any 32 available blocks. The two-read design uses **16× less transfer than all-or-nothing** on a healthy individual read, while enforcing the best possible two-read guarantee against isolated loss at this size. It uses twice the healthy traffic of systematic RS; it is an intermediate option, not a replacement for ordinary storage. The exact recovered bytes were checked for all 32 healthy reads and for seeded full reconstructions; the archive includes independent rank audits and an exhaustive small instance. No cloud timing, corruption tolerance, or encryption claim.

[Reproduction ZIP: implementation, range-read demo, and verification results](applications/two-read-archive-demo.zip)

### Exact record reads on real web-archive captures

A byte-addressed archive fetches indexed records, not fixed-size coding blocks. On two [public ArchiveBox test captures](https://github.com/ArchiveBox/archivebox-wacz-replay/tree/9f4ee79fe0c99755a2a0ad64b0bf3066486b62c7/tests/fixtures), contiguous block placement meant that losing five source blocks could make as few as **two indexed records** undetermined. A record-aware placement first puts several complete small records in every source block, then fills the gaps.

| Capture | Indexed records | Minimum with contiguous placement | Minimum with record-aware placement |
| --- | ---: | ---: | ---: |
| Hacker News discussion | 511 | 2 | 41 |
| Sweeting.me | 196 | 2 | 27 |

Each minimum is over all 376,992 ways that five of 36 stored blocks could be unavailable. The coded payload was the same size; the placement added about 5.1 KB and 3.6 KB of compressed lookup metadata, respectively. The predicted cold payload transfer dropped slightly versus contiguous paired placement, but was still 1.71× and 1.64× ordinary WACZ range reads, respectively. The prototype reconstructed every indexed record byte-for-byte; the range counts are calculated, not browser timings. This protects the exact bytes in the modeled archive against isolated loss; it does not show how many pages or facts would disappear, or that operators demand this property.

The simple placement rule is not always an improvement. A second check on three [public Webrecorder examples](https://github.com/webrecorder/example-webarchive/tree/9cdc4a5b46471a40467efebd1e3bee6a8cb39cb1/items) yielded seven WARC members where the rule fit. It improved five and regressed two (277 to 255 and 285 to 278). The other members did not fit even one whole reserved record per block. An operator should score both placements before choosing; the replay code accepts these WACZ files as additional arguments.

[Reproduction ZIP: record-aware packer, verification, and results](applications/wacz-record-placement.zip)
