# Verification

Use Lean `4.35.0` with the checked-in toolchain and lockfiles. Python 3.11
or newer is required for the source checker. Run the inexpensive inventory,
source contracts, dependency layout, placeholder and documentation checks with

```sh
python3 verification/check.py
```

To build the project, build the solution modules and consume all 48 target
types with transitive axiom reports, run

```sh
scripts/verify.sh
```

The consumer in [verification/Check.lean](verification/Check.lean) applies
each target at its inferred full type. The independently recorded challenge
signatures and their section contexts are in
[statements.json](verification/statements.json). Native Comparator checks the
exact elaborated agreement and meaning-bearing definitions.

On Linux with working Bubblewrap namespaces, run the integrated Comparator with

```sh
scripts/verify-comparator.sh /tmp/interlacing-checks
```

Select configurations after the output directory, for example

```sh
scripts/verify-comparator.sh /tmp/interlacing-unequal --skip-build unequal
```

The [configurations](comparators/configs) retain the 14 original groups and
48 declarations. The challenge placeholders are confined to nine designated
`Challenge.lean` files. Solutions and production source contain no proof holes
or declared axioms. Only `propext`, `Quot.sound` and `Classical.choice` are
permitted in accepted solution closures. Mathematical hypotheses, including
supplied stochastic models and eigenrelations, are recorded separately in
[CORRESPONDENCE.md](CORRESPONDENCE.md).

The comparator wrapper uses at most two CPUs and a default 45-minute
per-command timeout. It writes commands, outputs and exit statuses to the
specified directory. The default mathematical Lake target excludes challenges.
Some trusted challenge imports expose the existing reference proofs for
15 targets. The suite provides retrospective statement and proof checks.

The rootless Docker arrangement is retained for systems whose host namespaces
block Bubblewrap. Build the local runtime image and use the same wrapper.

```sh
docker build -t interlacing-check-runtime -f comparators/Dockerfile comparators
scripts/verify-comparator.sh /tmp/interlacing-docker --docker interlacing-check-runtime
```

The outer container has no network, added capabilities or credential mounts.
The toolchain and fetched public packages are mounted read-only. Docker's
seccomp and masked-path restrictions are relaxed to let the real inner
Bubblewrap sandbox create its namespaces and proc mount. Fetch the pinned
public dependencies and prepare their build artifacts before running offline.

The retained lower-memory arrangement exports both modules and runs the pinned
Lake comparison and axiom functions in a separate process, then Con-Ron in
verified single-worker mode. It also checks the solution against compiled
imports using native Lean. The full-export Con-Ron verdict and the scoped
native verdict have distinct status rows.

```sh
scripts/verify-export.sh /tmp/interlacing-export interlacing-check-runtime regular
```

Run that command from the package root after building the pair. The output
directory needs space for both uncompressed exports. The command intentionally
returns 1 for a staged run. Inspect `status.tsv` for the individual checks.
`RECOVERY_INTEGRATED=1` tries integrated Comparator on the retained exports,
which still requires full native replay. `RECOVERY_NATIVE_STANDALONE=1` also
tries a separate native replay on the export. The comparison driver links the
pinned Lake library, with `RECOVERY_INTERPRETED_COMPARE=1` selecting `lean --run`.

The [verification report](VERIFICATION_REPORT.md) distinguishes the historical
compiled checks from the source-preservation and packaging checks.
