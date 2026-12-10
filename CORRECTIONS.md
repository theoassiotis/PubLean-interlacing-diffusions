# Corrections and differences from the paper

This document concerns *Interlacing Diffusions*, arXiv:1607.07182v3,
14 February 2019. Page references refer to that version. Stable issue
identifiers distinguish printed formulas, proof replacements and limits of
formalised scope. Supporting implementation links name the mathematical
modules, with complete theorem scope given in
[CORRESPONDENCE.md](CORRESPONDENCE.md).
[Paper](https://arxiv.org/pdf/1607.07182v3)

## Printed formulas and definitions

| ID and location | Printed issue | Corrected formulation and justification | Implementation and effect |
|---|---|---|---|
| IR-01, p. 17, first display after (26), compare (24) | The product repeats the dual speed at `y₁`. | Use `∏ᵢ m̂(yᵢ)`. Substitution of the fibre measure in (24) into the composition forces each individual lower coordinate. For nonconstant speed and lower rank at least two the repeated-coordinate formula differs. | [ActualFellerWeightedFibreKernel.lean](InterlacingDiffusions/Kernel/ActualFellerWeightedFibreKernel.lean) and the literal weighted fibre definitions use coordinate products. This affects every normalized link and propagated h-function. |
| IR-02, p. 14, support paragraph after (20) | The equal-size upper push is described at `Yᵢ₋₁=Xᵢ`. | For `i<n` it acts at `Yᵢ₊₁=Xᵢ`; the final upper wall is the physical right endpoint when accessible. Equal interlacing is `Yᵢ≤Xᵢ≤Yᵢ₊₁`. The printed previous coordinate is incompatible with strict Y order and gives an undefined zeroth coordinate. | [TwoLevelSourceWallIndices.lean](InterlacingDiffusions/Stochastic/TwoLevelSourceWallIndices.lean) implements the next-coordinate support. Proposition 2.13 and its equal-size applications use this contact. |
| IR-03, p. 49, §5.1 | Skorokhod complementarity tests the unconstrained input `z`. | Test the constrained output `x` at both barriers. On `[0,2]` with input `−t`, the printed condition permits excess pushes away from contact. Support at the constrained path is the Skorokhod condition. | [SkorokhodMap.lean](InterlacingDiffusions/Reflection/SkorokhodMap.lean). This restores the constraint/uniqueness interpretation used by the moving-wall equations. |
| IR-04, p. 50, solution-map paragraph | The named net correction has the sign opposite to its preceding definition with `x=z+k`. | In the paper's component notation the net contribution is `K⁻−K⁺`; equivalently write lower push minus upper push. | [SkorokhodMap.lean](InterlacingDiffusions/Reflection/SkorokhodMap.lean) retains a positive lower and negative upper contribution. The stochastic equation signs themselves are preserved. |
| IR-05, p. 17 (27), Corollary 2.18, p. 18 proof of Theorem 2.19 | The joint transform labels its lower weight with the upper rank. | Use `ĥ_{n₁}` for the Y rank, hence `ĥ_n` in ordinary unequal size. The lifted eigenfunction depends on Y. | [RandomInitialKilledDoob.lean](InterlacingDiffusions/Kernel/RandomInitialKilledDoob.lean) and the actual coupling modules tilt by the lower coordinate weight. This repairs the label in unequal ranks. |
| IR-06, p. 61, final explicit coefficient in Lemma 6.2 proof | The coefficient omits a confluence factorial. | Multiply by `∏_{k=0}^{n−1} k!`. Ordinary derivatives give `det[hᵢ(zⱼ)]/V(z) → W(h)(x)/∏k!`. Factorials cancel in a quotient of two confluent determinants but remain in the final expanded density. | `InterlacingDiffusions.lemma62_of_source` uses `coalescenceFactorials n`. At rank three the missing factor would give half the Brownian mass. The abstract entrance transport of Corollary 2.20 is unaffected. |
| IR-07, p. 59, §6.1 resolvent argument | A speed-measure density is used with weighted symmetry. | The displayed identity `r(z,x)m(z)=m(x)r(x,z)` uses the Lebesgue resolvent density. A speed-measure density is symmetric without those weights. Use the matching approximate delta convention. | [SiegmundFullPathLaw.lean](InterlacingDiffusions/Analysis/SiegmundFullPathLaw.lean) and scalar density modules distinguish the measures. This corrects the proof convention for Lemma 2.2. |
| IR-13a, p. 36, Definition 3.32 | Laguerre speed is printed with exponent `α/2`. | For `a=2x`, `b=α−2x`, speed is proportional to `x^(α/2−1)e^(−x)` because `m=1/(a s′)` and `s′∝x^(−α/2)e^x`. | The general scale/speed definitions enforce the reciprocal formula. A dedicated stochastic Laguerre specialization of this paper is outside scope. Literal use of the printed speed would change its drift by two. |
| IR-13b, p. 23, Proposition 3.5 | The initial uniform fibre is printed with density one on `[0,x]`. | For `x>0` its probability density is `1/x`. The printed mass is `x`, and the proof's normalizer is `h(x)=x`. | [BesselThree.lean](InterlacingDiffusions/Stochastic/ScalarStartLaw/BesselThree.lean) uses the normalized law. This repairs the initial law of the intended BES(3) coupling. |
| IR-13c, p. 35, §3.7 posterior fibre | The displayed Bayes density omits a mass factor. | Multiply by `(d/2)_n=∏_{j=0}^{n−1}(d/2+j)` and use `k=n−1+d/2` for the matrix parameter. Columnwise integration of the printed fibre gives `1/(d/2)_n`; rank one gives `2/d`. | This is a correction in an omitted BESQ/Wishart application. No process-law export for that application is claimed. General fibre normalization is explicit throughout. |
| IR-13d, p. 40 after (41) | The determinant ground state is called strictly positive on the weak chamber. | State strict positivity on the strict chamber. A collision repeats determinant columns and forces zero. The orientation sign is chosen as in Remark 3.38. | [ActualSpectralGroundState.lean](InterlacingDiffusions/Stochastic/ScalarStartLaw/ActualSpectralGroundState.lean). This restricts the positivity domain used for the Doob transform. |

## Proof replacements and additional qualifications

### IR-08. Mixed positivity in Lemma 2.7, pp. 10–11

Coordinate monotonicity alone does not prove nonnegativity of the full mixed
derivative defining the block density. Nonnegative rectangular increments
of the actual scalar CDF determinant supply the required stronger sign
property before differentiation. The implemented proof uses finite rectangle
arguments, derivative limits and boundary extension in the actual models.
[FellerAbsorbedBlockPositivity.lean](InterlacingDiffusions/Stochastic/ScalarStartLaw/FellerAbsorbedBlockPositivity.lean)

This supplies an alternative positivity argument in the implemented regimes.
The full regular-endpoint (R)+(BC)-only scope is still partial. The
regular-wall proofs use the stated coefficient extensions and drift control.
For example, regular reflection with diffusion coefficient vanishing at the
endpoint may satisfy (BC) while failing the positive finite trace in (BC+).

### IR-09. Uniform approximation in the Proposition 5.1 proof, p. 50 (58)

A continuous coefficient of linear growth need not admit the asserted
uniform global Lipschitz approximation. The bounded positive example
`2+sin(x²)` is not uniformly continuous. A general repair would use locally
uniform approximants, a uniform growth bound and localization with the
necessary integrability argument.

The included existence theorem instead proves the Yamada–Watanabe case on
a compatible Brownian basis. It does not prove the weaker printed
continuous-linear-growth weak-existence statement. This limitation does not
remove the YW hypotheses of the central coupling theorems.
[ReflectedYWLifetimeExistence.lean](InterlacingDiffusions/Stochastic/ReflectedYWLifetimeExistence.lean)

### IR-10. Individual pushes at a collapsing terminal interval, pp. 51–52 (59)

The printed stopped expression evaluates both regulators at `t∧τ` although
only finite variation before `τ` has been established. A linearly collapsing
interval can require infinite regulator variation at its terminal time.
The classical original equation therefore holds on each `T<τ`, and the
process is killed at `τ`. An extended signed terminal correction is a
separate object. The actual killed kernels and coupling proofs use strict
survival and require no finite individual terminal pushes.
[ReflectedYWLifetimeData.lean](InterlacingDiffusions/Stochastic/ReflectedYWLifetimeData.lean)

### IR-11. Exhaustion in the density identification, p. 55, Proposition 5.4

The stopped density-martingale terminal values are not shown monotone, so
monotone convergence cannot justify the printed exhaustion step. The
implemented route first integrates against compactly supported tests,
uses the bound by the test sup norm, applies bounded optional stopping,
and passes to the limit by dominated convergence with the actual boundary
and killing estimates. It identifies finite measures and earlier-event
transitions in the covered endpoint regimes.
[SuppliedFixedStartSourceLaw.lean](InterlacingDiffusions/Stochastic/ScalarStartLaw/SuppliedFixedStartSourceLaw.lean)

### IR-12. Random barriers and the driving filtration, pp. 50, 53 and p. 18 (28)

A strong solution relative to a deterministic-barrier Brownian filtration
cannot be reused for arbitrary random barriers without their joint input
filtration. The statements include adapted barriers, Brownian increments
relative to the common past, the relevant independence from the lower
path and initial data, null completeness, and nonanticipative measurable
solution maps. These inputs support restart and the change of law.
A Markov barrier law alone does not supply them.
[SuppliedPredeathSystem.lean](InterlacingDiffusions/Stochastic/ScalarStartLaw/SuppliedPredeathSystem.lean)

### IR-14. Initial trace at killed starts, p. 54, Lemma 5.3

The printed initial limit on all weakly interlacing starts fails at a lower
collision. Two lower block rows coincide, so the positive-time determinant
is zero, while a continuous compact test may equal one at that start.
Restrict the trace to live starts, with strict lower order, or require tests
to vanish on killing faces. The direct trace export uses strictly alternating
interior starts. The all-live reflection-contact trace follows from actual
killed-law continuity but has no separate general trace export here.
[CompactLifetimeBlockInitialTrace.lean](InterlacingDiffusions/Stochastic/ScalarStartLaw/CompactLifetimeBlockInitialTrace.lean)

### IR-15. Fixed-time boundary mass, p. 54 after (61), using (60)

Zero elapsed boundary occupation implies zero contact probability only for
Lebesgue-almost every deterministic time. It does not by itself establish
zero boundary mass at each fixed time. The implemented density arguments
use actual fixed-time atomlessness and full live-space measure
identification, including reflecting faces. This supplies the needed
qualification without excluding physical reflection at random times.
[MovingWallContactAtomlessness.lean](InterlacingDiffusions/Stochastic/MovingWallContactAtomlessness.lean)

### IR-16. Conservative spectral construction, pp. 39–41, (40) and before (42)

Discrete spectrum and conservativity alone do not justify integrating the
spectral expansion against one or identifying the first mode with one.
For outward Ornstein–Uhlenbeck `L=½∂²+x∂`, the speed is proportional to
`e^(x²)` and the ground state is `e^(−x²)`, not the constant function.
The putative first survival coefficient diverges. The first two modes can
form a positive ECT system while the scale derivative used for (42)
changes sign.

The included conservative survival construction uses finite speed measure,
normalized to probability when the constant mode is literally one, with
actual semigroup spectral data, justified integrated convergence and
endpoint flux. Finite speed is a sufficient restriction and is not asserted
to be the weakest one. The scalar Hilbert basis remains an explicit input.
The general coupling theorem remains available whenever its own positive
lower weight, eigenrelation and finite upper normalizer hypotheses hold.
[ActualSpectralSurvivalAsymptotic.lean](InterlacingDiffusions/Stochastic/ScalarStartLaw/ActualSpectralSurvivalAsymptotic.lean) ·
[ConservativeSpectralConstant.lean](InterlacingDiffusions/Stochastic/ScalarStartLaw/ConservativeSpectralConstant.lean)

## Further interpretations and scope limits

- **IR-17, Proposition 3.1, (34), pp. 20–22.** The bottom instance uses
  `G₀=1` and `c₀=0`. The initial measure has total mass one when it
  initializes a probability array. Actual bottom-kernel identification and
  adjacent compatibility certificates appear in `proposition31_of_source`.
  This makes the base of the row induction explicit.
- **IR-18, §4 around (56).** The explanatory left-edge sentence uses the
  right-edge coordinate subscripts. Use the first coordinate in both
  successive rows, as dictated by (56), the figure and Proposition 4.2.
  `ActualEdgeSourceData.propositions41_42` implements both orientations.
- **IR-19, Proposition 3.28, pp. 34–35 and §3.8, p. 38.** The text uses
  `d` and `d*` inconsistently and calls a parameter the bottom dimension
  while its displayed offsets vanish at the top row. The same top/bottom
  ambiguity occurs in the OU/Laguerre/Jacobi row discussion. These
  application laws are omitted; no intended convention is imposed by a
  corresponding theorem here.

General degenerate starts, full inverse flows, arbitrary weaker regular-wall
hypotheses, general multilevel entrance transport and most named
applications retain the limitations of [CORRESPONDENCE.md](CORRESPONDENCE.md).
The pointwise confluent determinant limit is broader than the available
continuous reflected-process constructions through time zero.
