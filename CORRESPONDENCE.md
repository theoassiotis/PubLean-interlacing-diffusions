# Paper-to-Lean correspondence

The reference is Assiotis, O’Connell and Warren, *Interlacing Diffusions*,
arXiv:1607.07182v3, 14 February 2019. Page references use the printed paper.
The library covers general two-level kernels and coupling, selected
multilevel and edge laws, and the supporting analysis. The whole paper is
not claimed as formalised. [Paper](https://arxiv.org/pdf/1607.07182v3)

## Conventions and hypotheses

The scalar generator is `a ∂² + b ∂`, with noise `sqrt (2*a)` and dual
drift `a′−b`. Scale has derivative `k exp(−∫b/a)` for `k>0`, and speed
has density `1/(a s′)`. The compatible dual normalization makes the dual
scale derivative equal to the primal speed. Transition densities and block
kernels use Lebesgue measure. Full scalar CDFs retain absorbed endpoint
atoms; killed scalar densities exclude those atoms.

Paper superscripts count `(Y,X)` while Lean stores `(X,Y)`. Ordinary
unequal interlacing is `X₁≤Y₁≤X₂≤⋯≤Yₙ≤Xₙ₊₁`. Equal size is
`Y₁≤X₁≤⋯≤Yₙ≤Xₙ`; reverse unequal has one more Y coordinate.
`unequalInterlaces`, `equalInterlaces`, `greaterYInterlaces` and
`interlacingLiveSet` keep weak reflection contacts, strict lower order
and each physical interval distinct. The block indicator is `i≤j` for
ordinary unequal and `i<j` for the other orientations.

`ScalarDiffusionRegularOn` expresses (R). Feller scale/speed tests express
nonarrival at the relevant primal and dual ends. Regular-wall constructions
use (BC+) coefficient traces or their equivalent scalar-model packages.
`YWModulusData` expresses the squared noise modulus and reciprocal-integral
divergence; separate Lipschitz drift hypotheses remain explicit. Physical
reflecting visits are allowed. Killed measures restrict the original paths
to `t<τ`. Classical equations and finite individual regulators hold on
prefixes `T<τ`, without a claim of finite variation at a collapsing terminal
barrier.

Every normalized coupling retains the actual all-time killed lower
semigroup eigenrelation and `0 < h_{n+1}(x) < ∞` for the actual speed-weighted
fibre integral. These are substantive mathematical inputs. Abstract
intertwining algebra assumes its original kernel intertwining and lower
eigenrelation. It then proves normalization and transport consequences.
[Corrections and scope differences](CORRECTIONS.md)

## Production entry points

Except where a full namespace is displayed, names in the following table
have prefix `InterlacingDiffusions.Stochastic.ScalarStartLaw`.

| Paper result | Exact declaration or source module | Actual scope |
|---|---|---|
| §2.1 scale, speed and duality; §6.1 | `InterlacingDiffusions.ScalarDiffusionRegularOn` and the definitions in [ScalarDiffusionScale.lean](InterlacingDiffusions/Analysis/ScalarDiffusionScale.lean); [FellerSiegmund.lean](InterlacingDiffusions/Stochastic/ScalarStartLaw/FellerSiegmund.lean) | Actual scale/speed formulas and Feller interchange. The general generator-domain assertion on every endpoint extension is partial. |
| Lemma 2.2, (3)–(5) | [FellerMixedSiegmund.lean](InterlacingDiffusions/Stochastic/ScalarStartLaw/FellerMixedSiegmund.lean), [OneWallFellerSiegmund.lean](InterlacingDiffusions/Stochastic/ScalarStartLaw/OneWallFellerSiegmund.lean), [TwoRegularSiegmund.lean](InterlacingDiffusions/Stochastic/ScalarStartLaw/TwoRegularSiegmund.lean) | Full inclusive primal CDF and dual tail on the actual implemented scalar families, including the relevant endpoint atoms. General regular Feller duality under (R) alone is partial. |
| Proposition 2.5 | [FixedAnchorCoalescingCDFLaw.lean](InterlacingDiffusions/Stochastic/ScalarStartLaw/FixedAnchorCoalescingCDFLaw.lean), [FixedAnchorAbsorbedCoalescingCDF.lean](InterlacingDiffusions/Stochastic/ScalarStartLaw/FixedAnchorAbsorbedCoalescingCDF.lean) | Finite coalescing determinant identities in global-scale and compact absorbed models. Arbitrary Feller coalescing flows and the inverse-flow interpretation (22) are omitted. |
| Definitions 2.6 and 2.11, Remark 2.12, (12)–(13), (18)–(19) | [BlockFormula.lean](InterlacingDiffusions/Kernel/BlockFormula.lean), [LiveInterlacingCarrier.lean](InterlacingDiffusions/Kernel/LiveInterlacingCarrier.lean) | Literal four-block formulas and the three carrier conventions. |
| Lemma 2.7 | [FellerAbsorbedBlockPositivity.lean](InterlacingDiffusions/Stochastic/ScalarStartLaw/FellerAbsorbedBlockPositivity.lean), [OneWallRegularBlockPositivity.lean](InterlacingDiffusions/Stochastic/ScalarStartLaw/OneWallRegularBlockPositivity.lean), [TwoRegularBlockSign.lean](InterlacingDiffusions/Stochastic/ScalarStartLaw/TwoRegularBlockSign.lean) | Sign and subprobability mass in the implemented actual models. General regular-wall (R)+(BC) coverage is partial. |
| Propositions 2.9, 2.13 and 5.4–5.5 | `suppliedFixedUnequal_killedLaw_eq_block_of_nonregular_BC`, `suppliedFixedEqual_killedLaw_eq_block_of_nonregular_BC`, and their `_eq_bind_` variants | Fixed live starts, actual original equations, genuine killing and earlier-event transitions for nonregular boundary regimes. |
| Propositions 5.6–5.7 | `suppliedFixedUnequalRegular_killedLaw_eq_kernel`, `TwoRegularJointStage.unequalTwoRegular_killedLaw_eq_block`, `suppliedFixedEqualRightRegular_killedLaw_eq_block`, `exists_absorbingLeft_equal_sder_with_sourceBlock`, `finiteMixed_equal_fixed_supplied_killedLaw_eq_kernel` | One-wall and two-wall actual laws in their stated regular endpoint regimes. Reflection contacts and genuine physical killing are retained. |
| Propositions 2.10, 2.14–2.17, (17), (21), (23)–(27) | [ActualFellerTypedYProjection.lean](InterlacingDiffusions/Stochastic/ScalarStartLaw/ActualFellerTypedYProjection.lean), [ActualGreaterYBlockKernel.lean](InterlacingDiffusions/Stochastic/ScalarStartLaw/ActualGreaterYBlockKernel.lean), [TwoRegularWeightedKernel.lean](InterlacingDiffusions/Stochastic/ScalarStartLaw/TwoRegularWeightedKernel.lean) | Projection and weighted intertwining of the actual kernels. Regular-wall statements retain stronger hypotheses than the printed (R)+(BC)-only scope. |
| Theorem 2.19 and adjacent-size analogues | `actualFellerUnequalContinuousCoupling_nonregular_BC`, `actualFellerEqualContinuousCoupling_nonregular_BC`, `actualGreaterYContinuousCoupling_of_both_primalN` | Constructed continuous strict-upper-start couplings in all three nonregular orientations, with actual normalized lower fibre and independent original drivers. |
| Theorem 2.19, regular walls | [OneWallRegularDoobConstructedCoupling.lean](InterlacingDiffusions/Stochastic/ScalarStartLaw/OneWallRegularDoobConstructedCoupling.lean), [TwoRegularUnequalConstructedCoupling.lean](InterlacingDiffusions/Stochastic/ScalarStartLaw/TwoRegularUnequalConstructedCoupling.lean), and the `regular` comparator targets below | General strict-start regular coupling variants use actual scalar model packages, (BC+)/YW data, the lower eigenrelation and the finite positive upper normalizer. |
| Corollary 2.20 | `InterlacingComparator.transportEntrance`; [IntertwinedEntranceLaw.lean](InterlacingDiffusions/Kernel/IntertwinedEntranceLaw.lean) | Exact positive-time consistency for a supplied entrance family under normalized intertwining. A continuous original equation through zero needs additional construction. |
| Common-start discussion after Theorem 2.19 and §6.2 | `exists_nonregularUnequalDeterminantDoob_actualSDER_from_coincidence`, `exists_oneWallUnequalDeterminantDoob_actualSDER_from_coincidence`, `exists_twoRegularUnequalDeterminantDoob_actualSDER_from_coincidence` and rank-one companions | Actual unequal common-start SDERs. Higher ranks require determinant forms, local jets and nonzero Wronskians. Full-path centered restarts are asserted at the cofinal `initialContactTime j` cuts. Rank one allows an arbitrary positive finite actual killed lower eigenfunction. |
| Equal-size common start | `exists_actualFiniteMixedEqual_coincidence_SDER`, `exists_finiteMixedEqualRankOneDoob_actualSDER_from_coincidence` | Finite mixed interval, absorbing left and reflecting right primal endpoints. Rank `n+2` retains upper determinant/jets/Wronskian inputs, both individual pushes from zero, the random first lower point, entrance cylinder laws and full centered restarts at every positive cut. |
| Proposition 3.1, (31)–(36) | `proposition31_of_source`, `proposition31_single_row_nonregular`, `proposition31_single_row_oneRegular`, `proposition31_single_row_twoRegular` | Supplied original arrays with strict-interior Gibbs probability starts, actual bottom and adjacent source compatibility, clock noncollision, row natural Markov laws and the full fixed-time product law. General multilevel entrance transport and the symplectic analogue are omitted. |
| Proposition 3.2 | `proposition32`, `proposition32_of_supplied` | Actual full-line Brownian/Dyson coupling, deterministic strict upper start and normalized Vandermonde lower fibre. |
| Proposition 3.3 | `proposition33_of_supplied_brownian_entrance_law` and `proposition33_of_supplied_brownian_markov_pair` in [EntranceHistoryBrownian.lean](InterlacingDiffusions/Kernel/EntranceHistoryBrownian.lean) | Conditional upper Dyson entrance conclusion given actual joint positive-time entrance laws or joint marginals and earlier-event transitions. The joint law identification from arbitrary origin-start equations is additional. |
| Proposition 3.4 | `InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianGTCoalescence.proposition34` | Actual full-line common-start array with independent Brownian basis, two individual pushes, Gibbs and row Markov laws. Set the common point to zero for the printed statement. |
| Propositions 3.5–3.6 | `proposition35`, `proposition35_supplied`, `proposition36_positiveFirst`, `proposition36_wallStart`, `proposition36_supplied_positiveFirst` | BES(3)/reflected Brownian and rank-two half-line couplings. Density `1/x` in 3.5. Both interior and wall-start existence in 3.6; arbitrary supplied-pair recognition is strict-interior only. |
| Corollary 3.37, Remark 3.38, (39)–(41) | `actualLifetimeSpectralDeterminant_is_ground_state`, `actualFellerKMDoobKernel_spectral_ground_state`; [SpectralDeterminantExpansion.lean](InterlacingDiffusions/Analysis/SpectralDeterminantExpansion.lean) | Actual scalar spectral data, real continuous representatives and semigroup eigenrelations are inputs. Chamber expansion and compact uniform convergence are checked. Finite speed is used for integrated survival asymptotics. Positive ground states live on the strict chamber. |
| Proposition 3.39 | `suppliedSpectralUnequalDoob_markov_of_inaccessible_endpoints`, `suppliedSpectralUnequalDoob_one_wall`, `TwoRegularJointStage.suppliedSpectralUnequalDoob_two_regular`, `actualTwoRegularSpectralConstructedCoupling` | Conditional on the explicit finite-speed conservative spectral setup, mode smoothness, eigenrelations and ECT positivity. The scalar Hilbert basis is supplied. |
| Proposition 3.40, (44)–(51) | `weightedEigenfunctionRecursion_of_scalar_doob_density`, `weightedEigenfunctionRecursion_oneRegular`, `weightedEigenfunctionRecursion_twoRegular`; [WeightedWronskian.lean](InterlacingDiffusions/Analysis/WeightedWronskian.lean) | Conditional one-step scalar Doob transfer and weighted determinant/Wronskian formulas. The scalar density identity is an input. Full iterated probabilistic construction is partial. |
| Propositions 4.1–4.2 and Corollary 4.3 | `ActualEdgeSourceData.propositions41_42`, `sourceEdge_path_push_unique`, `ActualEdgeSourceData.corollary43` | Both literal edge determinants on the specified scalar coefficient family, earlier-event and natural Markov laws, same-driver path/push uniqueness and extremal probabilities at interior cuts. |
| Propositions 5.1–5.2 | `InterlacingDiffusions.Stochastic.exists_reflected_yw_wall_lifetime`, `InterlacingDiffusions.Stochastic.reflected_sqrt_two_wall_touch_pathwise_unique` | YW existence on a compatible Brownian basis and same-driver uniqueness before actual wall touch. Printed general continuous-linear-growth weak existence is outside scope. |
| Lemma 5.3 | `tendsto_actualLifetimeUnequalBlock_initial_trace_compact_test` | Direct compact-test trace on strict alternating interior starts. The printed all-weak-start claim needs a live-start restriction. A separate all-live-contact trace export is omitted. |
| Remark 6.1 | `actualFellerEqualWeightedY_intertwining` and regular variants | Rank-one unnormalized intertwining. The general two-way endpoint equivalence is partial. |
| §6.2, Lemma 6.2 | `InterlacingDiffusions.appendix_entranceDensity_derivative`, `InterlacingDiffusions.lemma62_of_source` | Pointwise confluent limits with ordinary derivatives, actual nested weights and the factorial coefficient. |

## Comparator targets

The following table gives every selected comparator declaration by its full
name. Each configuration identifies its challenge and solution module;
the corresponding Lean files expose the complete type. The production
entry points above carry the broader supporting implementation.

| Configuration | Exact declarations |
|---|---|
| [brownian-origin](comparators/configs/brownian-origin.json) | `InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianGTCoalescence.ComparatorApplications.proposition34` |
| [brownian](comparators/configs/brownian.json) | `InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications.proposition32`<br>`InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications.proposition33_of_supplied_brownian_markov_pair`<br>`InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications.proposition35`<br>`InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications.proposition36_positiveFirst`<br>`InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications.proposition36_wallStart`<br>`InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications.halfLineBrownianPairWallLink_initialPair` |
| [coincidence](comparators/configs/coincidence.json) | `InterlacingDiffusions.Comparator.TwoLevel.finiteMixedEqualCoincidenceSDER` |
| [edges](comparators/configs/edges.json) | `InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications.propositions41_42`<br>`InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications.sourceEdge_path_push_unique`<br>`InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications.corollary43` |
| [equal](comparators/configs/equal.json) | `InterlacingDiffusions.Comparator.TwoLevel.equalKilledLaw`<br>`InterlacingDiffusions.Comparator.TwoLevel.equalLowerProjection`<br>`InterlacingDiffusions.Comparator.TwoLevel.equalWeightedIntertwining`<br>`InterlacingDiffusions.Comparator.TwoLevel.equalStrictStartCoupling` |
| [foundations](comparators/configs/foundations.json) | `InterlacingComparator.vandermondeFibre`<br>`InterlacingComparator.brownianFibreProbability`<br>`InterlacingComparator.upperEigenintegral`<br>`InterlacingComparator.normalizedDoob`<br>`InterlacingComparator.transportEntrance` |
| [greaterY](comparators/configs/greaterY.json) | `InterlacingDiffusions.Comparator.TwoLevel.greaterYKilledLaw`<br>`InterlacingDiffusions.Comparator.TwoLevel.greaterYLowerProjection`<br>`InterlacingDiffusions.Comparator.TwoLevel.greaterYWeightedIntertwining`<br>`InterlacingDiffusions.Comparator.TwoLevel.greaterYStrictStartCoupling` |
| [multilevel](comparators/configs/multilevel.json) | `InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications.proposition31_of_source`<br>`InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications.proposition31_single_row_nonregular`<br>`InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications.proposition31_single_row_oneRegular`<br>`InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications.proposition31_single_row_twoRegular` |
| [reflected](comparators/configs/reflected.json) | `InterlacingDiffusions.Stochastic.ComparatorReflected.predeathExistence`<br>`InterlacingDiffusions.Stochastic.ComparatorReflected.predeathUniqueness` |
| [regular](comparators/configs/regular.json) | `InterlacingDiffusions.Comparator.TwoLevel.twoRegularUnequalConstructedCoupling`<br>`InterlacingDiffusions.Comparator.TwoLevel.oneWallUnequalConstructedCoupling`<br>`InterlacingDiffusions.Comparator.TwoLevel.finiteMixedEqualStrictStartCoupling`<br>`InterlacingDiffusions.Comparator.TwoLevel.greaterYTwoRegularStrictStartCoupling` |
| [scalar](comparators/configs/scalar.json) | `InterlacingDiffusions.Comparator.Scalar.nonregularDualCDF`<br>`InterlacingDiffusions.Comparator.Scalar.oneRegularDualCDF`<br>`InterlacingDiffusions.Comparator.Scalar.mixedRegularDualCDF`<br>`InterlacingDiffusions.Comparator.Scalar.twoRegularBlockPositive` |
| [spectral](comparators/configs/spectral.json) | `InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications.actualLifetimeSpectralDeterminant_is_ground_state`<br>`InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications.actualFellerKMDoobKernel_spectral_ground_state`<br>`InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications.actualTwoRegularSpectralConstructedCoupling`<br>`InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications.weightedEigenfunctionRecursion_twoRegular` |
| [unequal](comparators/configs/unequal.json) | `InterlacingDiffusions.Comparator.TwoLevel.unequalKilledLaw`<br>`InterlacingDiffusions.Comparator.TwoLevel.unequalLowerProjection`<br>`InterlacingDiffusions.Comparator.TwoLevel.unequalWeightedIntertwining`<br>`InterlacingDiffusions.Comparator.TwoLevel.unequalStrictStartCoupling` |
| [wronskians](comparators/configs/wronskians.json) | `InterlacingDiffusions.ComparatorApplications.appendix_entranceDensity_derivative`<br>`InterlacingDiffusions.ComparatorApplications.lemma62_of_source` |

## Coverage limits and trusted imports

Named process-law applications in §§3.2–3.8 beyond those listed above
remain omitted. These include arbitrary-rank half-line BES(3) arrays,
type B/D and symplectic arrays, trigonometric interval Brownian laws,
drifted and geometric Brownian families, BESQ/Wishart laws and
OU/Laguerre/Jacobi arrays. Selected Vandermonde, exponential and weighted
fibre identities are present as supporting algebra and do not supply those
stochastic specializations. Matrix-minor identifications and the cited
non-Markov claims are also outside the implemented scope.

The flow and inverse-flow interpretation of §2.3, full regular-wall
(R)+(BC)-only determinant coverage, general degenerate starts, a standalone
factor-two local-time equivalence, and full spectral iteration retain the
limits stated above. Proposition 5.1 is included under YW, with no claim
of its weaker continuous-linear-growth scope.

The foundations challenge uses Mathlib and separately stated kernel
and fibre definitions. The stochastic challenges use project imports
for actual scalar laws, carriers, equations and probability instances.
Fifteen of the 48 selected reference proof declarations are reachable
through the challenge import closure. The suite checks exact statement
agreement and the solution proof dependencies in this setting. Its trusted
imports and historical checking qualifications are described in
[VERIFICATION.md](VERIFICATION.md).
