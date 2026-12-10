# Interlacing Diffusions

A Lean formalisation of the general interlacing-diffusion results in
[Interlacing Diffusions, arXiv:1607.07182v3](https://arxiv.org/abs/1607.07182v3),
by Assiotis, O’Connell and Warren, dated 14 February 2019.

The library develops the block-determinant transition kernels, their
identification with reflected stochastic differential equations, projection
and intertwining identities, normalized Doob transforms, and the coupling
of Theorem 2.19 in the implemented endpoint regimes. It also contains the
multilevel law of Proposition 3.1, the edge transition determinants of
Propositions 4.1–4.2, moving-wall existence and uniqueness under
Yamada–Watanabe conditions, confluent determinant limits, and selected
Brownian and spectral applications.

The coupling results retain the all-time eigenrelation for the actual
killed lower semigroup and strict positivity and finiteness of the actual
upper normalizing integral. Regular-wall results use the explicit
coefficient-extension and stochastic hypotheses of their Lean statements.
The general results do not establish every application or every boundary
case printed in the paper.

[CORRESPONDENCE.md](CORRESPONDENCE.md) maps the results and their precise
scope to declarations. [CORRECTIONS.md](CORRECTIONS.md) gives printed
corrections, alternative proofs and mathematical limitations.

## Main entry points

The root module is `InterlacingDiffusions`. Source-facing declarations
include the three strict-start coupling families, `proposition31_of_source`,
`ActualEdgeSourceData.propositions41_42`,
`exists_reflected_yw_wall_lifetime`, and `lemma62_of_source`.
The correspondence table supplies their full namespaces and source modules.
The 48 comparator targets restate selected main conclusions with explicit
hypotheses in `comparators/`.

## Build

Install [Lean using elan](https://github.com/leanprover/elan).
`lean-toolchain` selects Lean 4.35.0. `lake-manifest.json` fixes the public
dependencies at exact revisions.

```sh
lake exe cache get
lake build
```

The required companion source is bundled under `vendor/laguerrePilot`,
`vendor/matrixBougerol` and `vendor/cauchyMoments` as local Lake packages.
See [DEPENDENCIES.md](DEPENDENCIES.md).

## Verify

With Python 3.11 or later, lightweight inventory and source checks run with

```sh
python3 verification/check.py
```

The build and statement/axiom checks and the comparator suite have separate
entry points.

```sh
bash scripts/verify.sh
bash scripts/verify-comparator.sh /tmp/interlacing-comparator-results
```

The comparator requires Linux and Bubblewrap with working user namespaces.
Its nine challenge files contain 48 intentional proof placeholders and
are outside the default production build. The matching solution files
supply proofs. [VERIFICATION.md](VERIFICATION.md) describes the supported
checking arrangements and requirements. [VERIFICATION_REPORT.md](VERIFICATION_REPORT.md)
records historical evidence and the checks performed on this package.

## Licence

This project is licensed under the [Apache License 2.0](LICENSE).
Included source retains applicable licences and notices as listed in
[THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).

[Citation](CITATION.cff) · [Mathematical references](REFERENCES.md)
