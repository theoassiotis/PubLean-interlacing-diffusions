# Verification report

The mathematical source is *Interlacing Diffusions*, arXiv:1607.07182v3,
14 February 2019. The token identity of the included mathematical sources is
recorded in [verification/source.json](verification/source.json). Exact file
hashes identify this package in [files.sha256](verification/files.sha256).

## Historical compiled verification on 6 December 2026

The integrated Lean 4.35.0 Comparator accepted 11 of 14 configurations,
covering 37 of 48 named targets. Those runs compared exact theorem types and
their defining declarations, checked the permitted axiom closure and received
native Lean kernel acceptance of the full solution exports. The five
Foundations targets also received Lean4Lean and Nanoda acceptance.

The `coincidence`, `regular` and `brownian` configurations reached native replay
after statement and axiom comparison. The native checker child exited 137
at the 16 GiB memory limit. Separate runs on hashed exports passed the pinned
Lake statement and axiom checks and Con-Ron's verified full-export replay for
all 11 targets in those groups. Native replay against compiled imports also
passed. The integrated native full-export checks for these three groups remain
incomplete.

The ordinary project build passed. It reused pinned compiled dependencies and
reported no unfinished-proof warnings in its production target. The first
unequal and equal comparator attempts rejected a structural wrapper-signature
mismatch. The corrected wrappers used explicit challenge signatures and the
same production proofs. Both reruns passed. The first host Bubblewrap launcher
could not set up its UID map, and initial container arrangements also blocked
namespace setup. The final rootless Docker arrangement ran real Bubblewrap and
completed the recorded checks.

[Historical outcomes and evidence-copy hashes](verification/evidence/historical.json)
record every configuration, staged exit code and retained log. The compressed
logs include successful and unsuccessful checks. Paths and historical source
identifiers have been redacted from public copies. The record gives original
and public SHA-256 values, including expanded log hashes, for each copy.
Full raw evidence remains separately preserved. No export file is included.
Export hashes bind the separate comparison and replay to the same bytes.

All recorded original comparator input hashes were matched to their fixed
source bytes during preparation. Those Lean sources have identical executable
tokens in this package, and the comparator JSON configurations are byte-for-byte
identical. This binds the historical evidence to the mathematical content.
The new relative dependency paths, relocated comparator source directory and
adapted entry points have source-level checks only.

## Packaging checks on 10 December 2026

Lightweight checks established executable-token preservation for all 3,456
included original Lean files, including the three bundled companion libraries
and all challenge and solution modules. The lexical check handles nested
comments, quoted identifiers, character literals, strings and interpolation.
Mathematical qualifications in the retained comments remain explicit.

Static checks cover the source inventory and hashes, 48 exact challenge
signature contracts, local module imports, bundled companion path resolution,
public dependency pins, isolated challenge placeholders, documentation links,
shell syntax and content screening. The [reproducible checker](verification/check.py)
validates the final snapshot. Separate source review confirmed the same
3,456 token identities and the bundled dependency import closure.

A fresh clean build, new compiled type/axiom checks and new comparator or kernel
replays of this packaged snapshot have not been performed. The historical
results above establish the stated source scope and do not constitute a fresh
clean build of the adapted package.
