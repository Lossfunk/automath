# Pillow FITS: keep calibration with the image it describes

## Applications of the result

**Reliability, not a speed claim.** Stock Pillow 13.0.0 decoded 5,456 pixels in two public Hubble STIS science extensions 32,768 counts above Astropy's physical values. The pending upstream [Pillow #10312](https://github.com/python-pillow/Pillow/pull/10312) already corrects signed reading and exposes scaling for the caller; both STIS extensions agree pixel-for-pixel after applying its metadata. The second science extension was tested independently by preserving its header and payload and pairing it with the original null primary.

**New regression test for the existing PR.** In a controlled copy of an Astropy Hubble WFPC2 fixture, change just the science extension's `INHERIT` card from T to F. No image bytes change. Native Pillow with the exact PR plugin still advertises the primary offset (+32,768). When a caller applies the advertised scale, all 1,600 pixels are wrong (first: 313 → 33,081). The explicitly non-inheriting case must ignore the primary offset under the [FITS inheritance convention](https://fits.gsfc.nasa.gov/registry/inherit.html). This is not a claim that the unchanged WFPC2 file is broken.

A local diff scopes only `BZERO` and `BSCALE` lookup to the selected HDU, with optional fallback to the primary if declared and with local cards taking precedence. It fixes the controlled case and preserves the original opt-in case. 18 synthetic controls (including inheritance absent, a local override, signed primary data, and a previous empty extension) and all 12 tests in the PR's FITS test file passed. The PR and local plugin used the same native Pillow 13.0.0 core: the upstream change modifies only Python FITS code and tests, not the native decoder. No whole-Pillow suite, generalized HDU parser fix, blank-pixel masking, or precision guarantee claimed.

Lean 4.19.0 verifies the integer calibration model's local precedence, non-inheritance, additive error and 16-bit identity; it does not verify Pillow. Best upstream destination is one regression-test follow-up to the existing PR, not a competing signedness PR. Nothing was posted.

### Reproduce

Use Python 3.12, `Pillow==13.0.0 astropy==8.0.3 numpy==2.5.5` and Lean 4.19.0. Run `bash fetch.sh`, `python replay.py`, and `lean ScaleScope.lean`. The archive contains scripts and the local diff, not the external files. To replay the PR's own FITS tests, copy the scoped plugin into a throwaway Pillow installation, get the PR head's test tree and run `python -m pytest -q Tests/test_file_fits.py` from that tree.
