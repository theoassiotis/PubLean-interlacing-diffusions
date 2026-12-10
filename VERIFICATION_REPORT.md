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
At the packaging stage, the relative dependency paths, relocated comparator
source directory and adapted entry points had source-level checks only. The
clean build below additionally exercises the default mathematical target and
its dependency resolution. Comparator entry points retain their historical
execution qualifications.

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

## Clean source build on 10 December 2026

The uploaded source commit `8aec707ac49f2df0aefefe333020d8b0667dc852` passed a fresh isolated
checkout build in the Cloud workspace on Linux x86_64, using a rootless Debian
container, Lean 4.35.0 and the exact locked public dependencies. All project
and bundled companion build directories were absent at the start. The build
had access to this release checkout, its toolchain and read-only standard
public dependency caches at their recorded clean revisions. Companion source
and build artifacts came from the release tree alone.

The ordinary default mathematical target and its required source dependencies
were compiled with

```sh
lake --no-cache --no-ansi --fail-fast build
```

The command exited 0 after 5487.85 seconds. It reported no
unfinished-proof warnings in that target. The separate source inventory check
passed all 3,456 mathematical token contracts, 48 exact challenge signatures
and the local dependency, placeholder and documentation checks.

Generated per-module setup JSON files were removed only after the corresponding
module completion trace was recorded. Completed generated C translation units
were archived in gzip form, with exact decompression checks, to bound disk use.
Compiled Lean artifacts and trace outputs were retained. The local build
archives preserve the C files for restoration if native-code targets are needed.
These generated artifacts are excluded from the source payload. The compilation
container used two CPUs, no network, and read-only
mounts for the compiler and public caches. No development companion checkout
or private compiled artifact was available inside it.

[Build result and exact inputs](verification/evidence/clean-build-2026-12-10.json) ·
[Build log](verification/evidence/clean-build-2026-12-10.log.gz) ·
[Source checks](verification/evidence/clean-build-source-checks-2026-12-10.txt)

This run establishes compilation of the default mathematical target from the
uploaded source. The historical comparator and axiom outcomes above retain
their original scope. New comparator checks, independent kernel/export replays,
Lean4Lean and compiled axiom audits were not run in this clean-build check.
Optional companion modules and comparator targets outside the default build
have their historical verification qualifications. The final verification commit adds documentation, evidence and a source-checker
cache-scope repair without changing mathematical code, build configuration or
dependency pins.

The original checker rejected a permitted symlink inside `.lake/packages`.
Its symlink policy now excludes `.lake`, `.git` and `__pycache__`, consistently
with its existing payload inventory. Public source-file and directory symlinks
remain rejected. The repaired checker passed against the same checkout and
cached dependency layout; the final source inventory was checked separately.
[Cache-layout diagnostic and repair check](verification/evidence/cache-layout-check-2026-12-10.txt)


### Production modules outside the root aggregator

Two additional production modules were compiled against the same freshly built
library, with the existing `autoImplicit = false` setting.

- `InterlacingDiffusions/Analysis/WeightedEigenfunctionRecursionWeights.lean` exited 0.
- `InterlacingDiffusions/Stochastic/ScalarStartLaw/OneWallMixedComparison.lean` exited 0.

The exact `lake env lean -DautoImplicit=false -o …` commands and timings are
recorded in the build result. These checks complete fresh compilation coverage
for all 2,598 paper production modules, including the root module. They do not
extend the scope of the optional companion, comparator or independent-checker
results. No mathematical source or build configuration was changed.
[Additional production-module log](verification/evidence/additional-production-modules-2026-12-10.log.gz)
