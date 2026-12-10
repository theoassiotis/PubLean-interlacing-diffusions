# Mathematical references

The principal source is Assiotis, O’Connell and Warren,
*Interlacing Diffusions*, arXiv:1607.07182v3, 14 February 2019.
Equation, theorem and page references in the correspondence and corrections
documents refer to this version.
[Paper](https://arxiv.org/abs/1607.07182v3)

The included proofs use scalar diffusion scale and speed measures,
Siegmund duality, Karlin–McGregor determinants, Doob transforms,
Skorokhod reflection in moving intervals, Yamada–Watanabe uniqueness,
Itô calculus and determinant confluence. Mathematical citations and precise
source locators are retained in the relevant Lean modules. The principal
paper's bibliography gives the source references for these constructions.

Mathlib supplies the underlying Lean measure theory, stochastic integration,
analysis and linear algebra interfaces at the revision listed in
[DEPENDENCIES.md](DEPENDENCIES.md). The bundled companion libraries supply
additional stochastic-calculus, localization and matrix-analysis results.
Their mathematical modules and legally required source notices are included.
[Third-party notices](THIRD_PARTY_NOTICES.md)
