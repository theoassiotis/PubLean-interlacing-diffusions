import InterlacingDiffusions.Kernel.EntranceHistoryBrownian
import InterlacingDiffusions.Stochastic.ScalarStartLaw.HalfLineBrownianPairWall

/-! Brownian application statements from Section 3 of arXiv:1607.07182v3. -/

set_option autoImplicit false
noncomputable section

section

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications

open ContinuousPathHorizon RandomInitialSourceBrownianBasis

local notation "A" => fullLineBrownianA

/-- Full-line Brownian construction from Proposition 3.2. -/
theorem proposition32 {n : ℕ} (x : StrictX (n+1)) :
    ∃ (ν : Measure (BrownianDysonPath (n+1)))
      (X : ℝ≥0 → BrownianDysonPath (n+1) → StrictY (n+2))
      (Y : ℝ≥0 → BrownianDysonPath (n+1) → StrictY (n+1))
      (hν : IsProbabilityMeasure ν),
      letI := hν
      ∃ (hX : ∀ t, StronglyMeasurable (X t)) (hY : ∀ t, StronglyMeasurable (Y t)),
        HasCanonicalReflectedSDER ν A fullLineBrownianB univ (InterlacingWallIndices.unequal (n+1)) ∧
        iIndepFun (fun (i : Fin (n+2)) (f : BrownianDysonPath (n+1)) =>
          (canonicalReflectedDriver i).comp f) ν ∧
        IndepFun (fun f : BrownianDysonPath (n+1) => canonicalReflectedDriverVector.comp f)
          (fun f => canonicalReflectedLowerRow.comp f) ν ∧
        (∀ᵐ f ∂ν, ∀ t, unequalInterlaces (f t).1.1 (f t).1.2 ∧
          (X t f).val = (f t).1.1 ∧ (Y t f).val = (f t).1.2) ∧
        ν.map (X 0) = Measure.dirac x ∧
        ν.map (Y 0) = brownianLiveKernel (n+1) x ∧
        ν.map (fun f => (X 0 f,Y 0 f)) = (brownianLiveKernel (n+1) x).map (Prod.mk x) ∧
        HasNaturalMarkovProperty ν X hX (gaussianDysonTransitions (n+2)) ∧
        HasNaturalMarkovProperty ν Y hY (gaussianDysonTransitions (n+1)) := by
  exact InterlacingDiffusions.Stochastic.ScalarStartLaw.proposition32 x

end InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications

end

section

set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis InterlacingDiffusions.Multilevel
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications

open ContinuousPathHorizon

attribute [local instance] gaussianSequenceMeasure_probability completion_probability

variable (n : ℕ)
local notation "S" => UnequalInitialLive (univ : Set ℝ) (n+1)

/-- The upper-row entrance and full natural-history Markov laws of Proposition 3.3 for a supplied actual joint law. -/
theorem proposition33_of_supplied_brownian_markov_pair
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℝ≥0 mΩ) (Z : ℝ≥0 → Ω → S) (hZ : ∀ t, Measurable (Z t))
    (hZa : ∀ t : ℝ≥0, 0 < t → Measurable[ℱ t] (Z t))
    (hMarg : ∀ t : ℝ≥0, 0 < t → μ.map (Z t) =
      brownianEntranceJointLink n ∘ₘ brownianEntranceUpperMeasure n t)
    (hTransition : ∀ s t : ℝ≥0, 0 < s → s ≤ t → ∀ C, MeasurableSet[ℱ s] C →
      (μ.restrict C).map (Z t) = (brownianEntranceJointTransitions n).kernel s t ∘ₘ (μ.restrict C).map (Z s))
    (X : ℝ≥0 → Ω → (Fin (n+2) → ℝ)) (hX : ∀ t, StronglyMeasurable (X t))
    (hRead : ∀ t : ℝ≥0, 0 < t → (fun ω => (Z t ω).val.1) =ᵐ[μ] X t)
    (hOrigin : ∀ᵐ ω ∂μ, X 0 ω = 0) (hc : ∀ ω, ContinuousAt (fun t => X t ω) 0) :
    μ.map (X 0) = Measure.dirac 0 ∧
      (∀ t : ℝ≥0, ∀ ht : 0 < t, μ.map (X t) =
        (brownianEntranceMeasure (n+2) ⟨t,ht⟩).map (Subtype.val : StrictY (n+2) → Fin (n+2) → ℝ)) ∧
      ∀ s t : ℝ≥0, 0 < s → s ≤ t →
        ∀ f : (Fin (n+2) → ℝ) → ℝ, Measurable f →
          ∀ C : ℝ≥0, (∀ x, ‖f x‖ ≤ (C : ℝ)) →
            μ[(fun ω => f (X t ω)) | Filtration.natural X hX s] =ᵐ[μ]
              fun ω => ∫ a : StrictY (n+2), f a.val
                ∂gaussianDyson (n+2) (t-s) (brownianEntranceUpperObservation n (X s ω)) := by
  exact InterlacingDiffusions.Stochastic.ScalarStartLaw.proposition33_of_supplied_brownian_markov_pair n μ ℱ Z hZ hZa hMarg hTransition X hX hRead hOrigin hc

end InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications

end

section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications
open RandomInitialSourceBrownianBasis ContinuousPathHorizon
attribute [local instance] gaussianSequenceMeasure_probability completion_probability

local notation "X" => halfLineBrownianCanonicalKilled
local notation "Y" => halfLineBrownianCanonicalFamilies.primal
local notation "G" => halfLineBrownianCanonicalFamilies.dual
local notation "hNull" =>
  scalar_null_initial gaussianSequenceMeasure constructedBrownian constructedBrownian_isBrownianReal
local notation "R" => halfLineBrownianR
local notation "D" => halfLineBrownianD
local notation "hc₁" => (by norm_num : (1 : ℝ) ∈ Ioi 0)
local notation "hk₁" => (by norm_num : (0 : ℝ) < 1)
local notation "q" => (⟨1,hc₁⟩ : Ioi (0 : ℝ))
local notation "v" => (⟨2,by norm_num⟩ : Ioi (0 : ℝ))
local notation "hN" => (fun _ hx _ hy hxy => halfLineBrownian_noise hx hy hxy)
local notation "Λ" => actualAbsorbingLeftEqualNormalizedLink (n := 0) (c := 1) (k := 1) R (fun _ => 1)
local notation "Q" => actualAbsorbingLeftEqualJointDoobKernel (n := 0) X Y G R R D hNull hc₁ hk₁
  0 halfLineBrownian_lipschitz scalarLinearYWModulus hN q v 0 (fun _ => 1)

/-- BES(3) coupling from Proposition 3.5 with the normalized uniform initial law. -/
theorem proposition35 (x : ℝ) (hx : 0 < x) :
    ∃ (ν : Measure HalfLineBrownianPath) (hν : IsProbabilityMeasure ν) (z₀ : HalfLineBrownianLive),
      letI := hν
      HasCanonicalOneWallReflectedSDER ν halfLineBrownianA halfLineBrownianB (Ioi 0)
        (InterlacingWallIndices.equal 1) true 0 ∧
      IndepFun (fun f : HalfLineBrownianPath => canonicalReflectedDriverVector.comp f)
        (fun f => canonicalReflectedLowerRow.comp f) ν ∧
      (∀ᵐ f ∂ν, ∀ t : ℝ≥0,
        (f t).1 ∈ interlacingLiveSet {z | equalInterlaces z.1 z.2}
          (insert 0 (Ioi 0)) (insert 0 (Ioi 0)) ∧ (f t).1.1 ∈ HalfLineBrownianState) ∧
      HasCanonicalEqualInteriorCouplingLaws ν z₀ (halfLineBrownianPoint x hx) Λ Q
        besselThree halfLineReflectedBrownian ∧
      ν.map (fun f => ((f 0).1.1 0,(f 0).1.2 0)) =
        ((ENNReal.ofReal x)⁻¹ • (volume : Measure ℝ).restrict (Icc 0 x)).map (Prod.mk x) := by
  exact InterlacingDiffusions.Stochastic.ScalarStartLaw.proposition35 x hx

end InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications

end

section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications
open RandomInitialSourceBrownianBasis
attribute [local instance] gaussianSequenceMeasure_probability completion_probability

local notation "Y" => halfLineBrownianCanonicalFamilies.primal
local notation "G" => halfLineBrownianCanonicalFamilies.dual
local notation "hNull" =>
  scalar_null_initial gaussianSequenceMeasure constructedBrownian constructedBrownian_isBrownianReal
local notation "R" => halfLineBrownianR
local notation "D" => halfLineBrownianD
local notation "hc₁" => (by norm_num : (1 : ℝ) ∈ Ioi 0)
local notation "hk₁" => (by norm_num : (0 : ℝ) < 1)
local notation "q" => (⟨1,hc₁⟩ : Ioi (0 : ℝ))
local notation "v" => (⟨2,by norm_num⟩ : Ioi (0 : ℝ))
local notation "hN" => (fun _ hx _ hy hxy => halfLineBrownian_noise hx hy hxy)
local notation "huv" => (by norm_num : (q : ℝ) < (v : ℝ))
open ContinuousPathHorizon OneWallRegularTwoLevelStage

local notation "V" => ReflectedPathValues (Fin 2) (Fin 1)
local notation "w" => InterlacingWallIndices.unequal 1
local notation "Λ" => actualOneWallUnequalNormalizedLink (wall := 0)
  (a := halfLineBrownianA) (b := halfLineBrownianB) (c := 1) (k := 1) (n := 0)
  (R).isOpen halfLineBrownianH
local notation "Qh" => (Y).actualOneWallUnequalYDoobKernel (n := 0)
  G R D hNull hc₁ hk₁ 0 halfLineBrownian_lipschitz scalarLinearYWModulus hN q q v huv
  halfLineBrownian_upperSigma
local notation "Pd" => actualFellerKMDoobKernel (n := 1) G (R).dual hNull hc₁
  (one_div_pos.mpr (mul_pos ((R).positive 1 hc₁) hk₁))

/-- Proposition 3.6 at an interior strict start, with the general one-wall conclusion instantiated at the literal Brownian data. -/
theorem proposition36_positiveFirst (x : HalfLineBrownianPairState) :
    let z₀ : HalfLineBrownianPairLive := regularStrictFibrePair (wall := 0) x (R).ordConnected (StrictUnequalInitialFibre.midpoint x)
    ∃ (ν : Measure C(ℝ≥0,V)) (hν : IsProbabilityMeasure ν),
      letI := hν
      let raw (t : ℝ≥0) (f : C(ℝ≥0,V)) := (f t).1
      let J (t : ℝ≥0) (f : C(ℝ≥0,V)) := observationIn z₀ (fun z : V => z.1) (f t)
      let X (t : ℝ≥0) (f : C(ℝ≥0,V)) := (raw t f).1
      let Yobs (t : ℝ≥0) (f : C(ℝ≥0,V)) := liveYProjection (J t f)
      let hX (t : ℝ≥0) : StronglyMeasurable (X t) :=
        (measurable_fst.comp (measurable_fst.comp (ContinuousMap.measurable_eval t))).stronglyMeasurable
      HasCanonicalOneWallReflectedSDER ν halfLineBrownianA halfLineBrownianB (Ioi 0) w true 0 ∧
      (∀ s t : ℝ≥0, s ≤ t → Indep
        (MeasurableSpace.comap (fun f : C(ℝ≥0,V) =>
          canonicalReflectedDriverVector (f t) - canonicalReflectedDriverVector (f s)) inferInstance)
        (canonicalFiltration s) ν) ∧
      iIndepFun (fun i (f : C(ℝ≥0,V)) => (canonicalReflectedDriver i).comp f) ν ∧
      IndepFun (fun f : C(ℝ≥0,V) => canonicalReflectedDriverVector.comp f)
        (fun f => canonicalReflectedLowerRow.comp f) ν ∧
      (∀ᵐ f ∂ν, ∀ t, raw t f ∈ HalfLineBrownianPairLive ∧ StrictMono (X t f) ∧
        (Yobs t f).val = (raw t f).2) ∧
      (∀ t, ∀ᵐ f ∂ν, X t f ∈ (HalfLineBrownianPairState : Set (Fin 2 → ℝ))) ∧
      ν.map (X 0) = Measure.dirac x.val ∧
      ν.map (Yobs 0) = (Λ x).map (liveYProjection : HalfLineBrownianPairLive → HalfLineBrownianState) ∧
      (∃ M : MarkovTransitionFamily HalfLineBrownianPairLive,
        (∀ s t, M.kernel s t = Qh (t-s) (fellerDoobEigenvalue 0 (t-s)) halfLineBrownianH) ∧
        HasMarkovFiniteDimensionalLaws ν J (Λ x) M) ∧
      (∃ (P : MarkovTransitionFamily HalfLineBrownianState) (hY : ∀ t, StronglyMeasurable (Yobs t)),
        (∀ s t, P.kernel s t = Pd (t-s) (fellerDoobEigenvalue 0 (t-s)) halfLineBrownianH) ∧
        HasNaturalMarkovProperty ν Yobs hY P) ∧
      (∀ (s t : ℝ≥0), s ≤ t → ∀ (f : (Fin 2 → ℝ) → ℝ), Measurable f →
        ∀ C : ℝ≥0, (∀ a, ‖f a‖ ≤ (C : ℝ)) →
        ν[(fun ω => f (X t ω)) | Filtration.natural X hX s] =ᵐ[ν]
          fun ω => ∫ a, f a.val ∂halfLineBrownianPairKernel (t-s) (observationIn x id (X s ω))) ∧
      (∀ (t : ℝ≥0) (f : HalfLineBrownianState → ℝ), Measurable f → ∀ C : ℝ≥0, (∀ y, ‖f y‖ ≤ (C : ℝ)) →
        ν[(fun ω => f (Yobs t ω)) | Filtration.natural X hX t] =ᵐ[ν]
          fun ω => ∫ y, f y ∂(Λ (observationIn x id (X t ω))).map (liveYProjection : HalfLineBrownianPairLive → HalfLineBrownianState)) := by
  exact InterlacingDiffusions.Stochastic.ScalarStartLaw.proposition36_positiveFirst x

end InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications

end

section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2300000
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications
open RandomInitialSourceBrownianBasis
attribute [local instance] gaussianSequenceMeasure_probability completion_probability constructedBrownianDriverMeasure_probability

open ContinuousPathHorizon OneWallRegularTwoLevelStage

local notation "V" => ReflectedPathValues (Fin 2) (Fin 1)
local notation "w" => InterlacingWallIndices.unequal 1

/-- Proposition 3.6 at the physical reflecting wall, with the source type written out. -/
theorem proposition36_wallStart (b : ℝ) (hb : 0 < b) :
    let x := halfLineBrownianPairWallZeroStart b hb
    ∃ (ν : Measure C(ℝ≥0,V)) (hν : IsProbabilityMeasure ν),
      letI := hν
      let J (t : ℝ≥0) (f : C(ℝ≥0,V)) :=
        observationIn (halfLineBrownianPairWallStart x) (fun z : V => z.1) (f t)
      ∃ (M : MarkovTransitionFamily HalfLineBrownianPairLive)
        (hJ : ∀ t, StronglyMeasurable (J t)),
      HasCanonicalOneWallReflectedSDER ν halfLineBrownianA halfLineBrownianB (Ioi 0) w true 0 ∧
      (∀ s t : ℝ≥0, s ≤ t → Indep
        (MeasurableSpace.comap (fun f : C(ℝ≥0,V) =>
          canonicalReflectedDriverVector (f t)-canonicalReflectedDriverVector (f s)) inferInstance)
        (canonicalFiltration s) ν) ∧
      iIndepFun (fun i (f : C(ℝ≥0,V)) => (canonicalReflectedDriver i).comp f) ν ∧
      IndepFun (fun f : C(ℝ≥0,V) => canonicalReflectedDriverVector.comp f)
        (fun f => canonicalReflectedLowerRow.comp f) ν ∧
      (∀ᵐ f ∂ν, ∀ t : ℝ≥0, (f t).1 ∈ HalfLineBrownianPairLive ∧ StrictMono ((f t).1.1) ∧ (J t f).val=(f t).1) ∧
      (∀ s t, M.kernel s t=halfLineBrownianPairWallJoint (t-s)) ∧
      HasMarkovFiniteDimensionalLaws ν J (halfLineBrownianPairWallLink x) M ∧
      ν.map (fun f => halfLineBrownianPairWallUpperObservation x (J 0 f))=Measure.dirac x ∧
      HasNaturalMarkovProperty ν (fun t f => halfLineBrownianPairWallUpperObservation x (J t f))
        (fun t => ((measurable_halfLineBrownianPairWallUpperObservation x).comp (hJ t).measurable).stronglyMeasurable)
        halfLineBrownianPairWallTransitions ∧
      HasNaturalMarkovProperty ν (fun t => liveYProjection ∘ J t)
        (fun t => (measurable_liveYProjection.comp (hJ t).measurable).stronglyMeasurable)
        halfLineBrownianPairWallLowerTransitions ∧
      ∀ t, ∀ᵐ f ∂ν, (halfLineBrownianPairWallUpperObservation x (J t f)).val=(f t).1.1 := by
  exact InterlacingDiffusions.Stochastic.ScalarStartLaw.proposition36_wallStart b hb

end InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications

end

section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications

/-- The literal initial pair law for the physical wall carrier, including the normalized linear lower density. -/
theorem halfLineBrownianPairWallLink_initialPair (x : HalfLineBrownianPairWallState) :
    Measure.map (fun z : HalfLineBrownianPairLive => (z.val.1,z.val.2 0)) (halfLineBrownianPairWallLink x) =
      Measure.map (Prod.mk x.val) (halfLineBrownianPairInitialMeasure (x.val 0) (x.val 1)) := by
  exact InterlacingDiffusions.Stochastic.ScalarStartLaw.halfLineBrownianPairWallLink_initialPair x

end InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications

end
