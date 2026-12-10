# Dependencies

Lean is pinned to `leanprover/lean4:v4.35.0`, compiler revision
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Mathlib is pinned to
`56a005855ea17e0b0958f73ec801ae140b0a1679`. All public transitive pins are
recorded in [source.json](verification/source.json) and the Lake lockfiles.

Three source libraries are bundled locally.

| Directory | Modules | Role |
| --- | --- | --- |
| `vendor/laguerrePilot` | `LaguerrePilot`, `LaguerreGeneral`, `LaguerreEvolution` | Scalar stochastic integrals, stopping, localization, Itô calculus and SDE construction |
| `vendor/matrixBougerol` | `MatrixBougerol` | Stochastic integral locality, finite driver Itô formulas and SDE arguments |
| `vendor/cauchyMoments` | `CauchyMoments` | Transitive analytic and probability inputs used by Matrix Bougerol |

The bundled libraries retain their namespaces and import paths. Their source
content is identified by [the token ledger](verification/lean-sources.json).
Matrix Bougerol uses the same bundled Laguerre library as the main project.
All companion requirements resolve to relative paths inside this tree.
The package contains source only. Build artifacts and toolchains are obtained
with the pinned standard Lean and Lake installation.

The original TOML Lake format and default mathematical target are retained.
The comparator library uses `srcDir = "comparators"` so its existing module
names and JSON configuration interfaces are preserved.
