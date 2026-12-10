import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedDoobContinuousCoupling
import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularContinuousCoupling
import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobConstructedCoupling
import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUnequalConstructedCoupling
import InterlacingDiffusions.Stochastic.OneWallRegularCanonicalCouplingLaw
import InterlacingDiffusions.Stochastic.RandomInitialConstructedBrownianCouplings
import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedMarginalDoobSemigroup
import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedRandomProductBasis
import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualInteriorFibreProduct
import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularContinuousFromBasis
import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularProductBasis
import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobFiniteHorizons
import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedCanonicalFamilies
import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularCanonicalFamilies
import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedUpperDoobPaths
import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUnequalDoobContinuousCoupling

/-! Theorem 2.19 and its equal-size and opposite unequal analogues for
regular endpoints, using the actual scalar and two-level laws. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

section TwoRegularUnequal

open ScalarTwoRegularSiegmundFamily

attribute [local instance] constructedScalarMeasure_probability

variable {a b : ℝ → ℝ} {l u c : ℝ} {n : ℕ}
  (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l < u)
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
  (Ly : ℝ≥0) (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) (Ioo l u))
  (hc : c ∈ Ioo l u) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)

local notation "C" => canonicalTwoRegularFamilies R hlu Dₗ Dᵤ hc
local notation "F" => TwoRegularCanonicalFamilies.primal C
local notation "G" => TwoRegularCanonicalFamilies.dual C
local notation "hNull" => constructedScalarFiltration_null_initial
local notation "Rd" => dualInteriorRegular (E := TwoRegularCanonicalFamilies.extension C)
local notation "hkhat" => one_div_pos.mpr
  (mul_pos ((TwoRegularCanonicalFamilies.extension C).regular.positive c (mem_univ c)) one_pos)
local notation "Kdual" => actualFellerKMKernel (n := n+1) G Rd hNull hc hkhat
local notation "H" => actualTwoRegularUnequalNormalizer a b l u c n

include hρ hNoise Ly hyb in
/-- The unequal Theorem 2.19 coupling with two regular reflecting primal walls.
The scalar families are the canonical constructed families. -/
theorem _root_.InterlacingDiffusions.Comparator.TwoLevel.twoRegularUnequalConstructedCoupling
    (x : interiorStrictChamber (Ioo l u) (n+2)) (rate : ℝ)
    (h : interiorStrictChamber (Ioo l u) (n+1) → ℝ≥0∞)
    (hh : Measurable h) (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = fellerDoobEigenvalue rate t * h y)
    (hH : ∀ x', 0 < H h x' ∧ H h x' < ∞) :
    TwoRegularJointRandomStage.ActualTwoRegularUnequalContinuousCoupling
      F hlu hNull Lb hb R G hc x rate h := by
  apply InterlacingDiffusions.Stochastic.ScalarStartLaw.actualTwoRegularUnequalConstructedBrownianCoupling <;> assumption

end TwoRegularUnequal

section OneWallUnequal

open ContinuousPathHorizon RandomInitialSourceBrownianBasis OneWallRegularTwoLevelStage

attribute [local instance] gaussianSequenceMeasure_probability completion_probability
  constructedBrownianDriverMeasure_probability

variable {a b : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {isLower : Bool} {n : ℕ}
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (hWall : wall ∈ closure I)
  (hSide : ∀ z ∈ I, if isLower then wall < z else z < wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y)) ^ 2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hSigma : if isLower then scalarFellerUpperSigma a b I c k q₀.val = ⊤
    else scalarFellerLowerSigma a b I c k q₀.val = ⊤)

local notation "F" =>
  OneWallKernelFamilies.primal (canonicalOneWallKernelFamilies R D hc hWall hSide L hb hρ hNoise)
local notation "G" =>
  OneWallKernelFamilies.dual (canonicalOneWallKernelFamilies R D hc hWall hSide L hb hρ hNoise)
local notation "hNull" =>
  scalar_null_initial gaussianSequenceMeasure constructedBrownian constructedBrownian_isBrownianReal

variable (x : interiorStrictChamber I (n+2)) (rate : ℝ)
  (h : interiorStrictChamber I (n+1) → ℝ≥0∞)

local notation "Y" => interiorStrictChamber I (n+1)
local notation "Xi" => interiorStrictChamber I (n+2)
local notation "Live" => interlacingLiveSet (unequalInitialWeak (n+1)) (insert wall I) I
local notation "H" => actualOneWallUnequalNormalizer
  (wall := wall) (a := a) (b := b) (c := c) (k := k) (n := n) R.isOpen h
local notation "Λ" => actualOneWallUnequalNormalizedLink
  (wall := wall) (a := a) (b := b) (c := c) (k := k) (n := n) R.isOpen h
local notation "η" => fellerDoobEigenvalue rate
local notation "Kdual" => actualFellerKMKernel (n := n+1) G R.dual hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "V" => ReflectedPathValues (Fin (n+2)) (Fin (n+1))
local notation "w" => InterlacingWallIndices.unequal (n+1)
local notation "XA" => Fin (n+2) → ℝ
local notation "Qh" => OneWallLifetimeKernelFamily.actualOneWallUnequalYDoobKernel (n := n) F G R D hNull hc hk
  L hb hρ hNoise q₀ u v huv hSigma
local notation "Ph" => OneWallLifetimeKernelFamily.actualOneWallUnequalUpperDoobKernel (n := n) F G R D hNull hc hk
  L hb hρ hNoise q₀ u v huv hSigma
local notation "Pd" => actualFellerKMDoobKernel (n := n+1) G R.dual hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))

include huv hSigma in
/-- The unequal Theorem 2.19 coupling with one regular reflecting primal wall
and canonical constructed scalar families. -/
theorem _root_.InterlacingDiffusions.Comparator.TwoLevel.oneWallUnequalConstructedCoupling
    (Ly : ℝ≥0) (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
    (hh : Measurable h) (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η t * h y)
    (hH : ∀ x' : Xi, 0 < H x' ∧ H x' < ∞) :
    let z₀ : Live := regularStrictFibrePair (wall := wall) x R.ordConnected (StrictUnequalInitialFibre.midpoint x)
    ∃ (ν : Measure C(ℝ≥0,V)) (hν : IsProbabilityMeasure ν),
      letI := hν
      let raw (t : ℝ≥0) (f : C(ℝ≥0,V)) := (f t).1
      let J (t : ℝ≥0) (f : C(ℝ≥0,V)) := observationIn z₀ (fun z : V => z.1) (f t)
      let X (t : ℝ≥0) (f : C(ℝ≥0,V)) := (raw t f).1
      let Yobs (t : ℝ≥0) (f : C(ℝ≥0,V)) := liveYProjection (J t f)
      let hX (t : ℝ≥0) : StronglyMeasurable (X t) :=
        (measurable_fst.comp (measurable_fst.comp (ContinuousMap.measurable_eval t))).stronglyMeasurable
      HasCanonicalOneWallReflectedSDER ν a b I w isLower wall ∧
      (∀ s t : ℝ≥0, s ≤ t → Indep
        (MeasurableSpace.comap (fun f : C(ℝ≥0,V) =>
          canonicalReflectedDriverVector (f t) - canonicalReflectedDriverVector (f s)) inferInstance)
        (canonicalFiltration s) ν) ∧
      iIndepFun (fun i (f : C(ℝ≥0,V)) => (canonicalReflectedDriver i).comp f) ν ∧
      IndepFun (fun f : C(ℝ≥0,V) => canonicalReflectedDriverVector.comp f)
        (fun f => canonicalReflectedLowerRow.comp f) ν ∧
      (∀ᵐ f ∂ν, ∀ t, raw t f ∈ Live ∧ StrictMono (X t f) ∧
        (Yobs t f).val = (raw t f).2) ∧
      (∀ t, ∀ᵐ f ∂ν, X t f ∈ (Xi : Set XA)) ∧
      ν.map (X 0) = Measure.dirac x.val ∧
      ν.map (Yobs 0) = (Λ x).map (liveYProjection : Live → Y) ∧
      (∃ M : MarkovTransitionFamily Live,
        (∀ s t, M.kernel s t = Qh (t-s) (η (t-s)) h) ∧
        HasMarkovFiniteDimensionalLaws ν J (Λ x) M) ∧
      (∃ (P : MarkovTransitionFamily Y) (hY : ∀ t, StronglyMeasurable (Yobs t)),
        (∀ s t, P.kernel s t = Pd (t-s) (η (t-s)) h) ∧
        HasNaturalMarkovProperty ν Yobs hY P) ∧
      (∀ (s t : ℝ≥0), s ≤ t → ∀ (f : XA → ℝ), Measurable f →
        ∀ C : ℝ≥0, (∀ a, ‖f a‖ ≤ (C : ℝ)) →
        ν[(fun ω => f (X t ω)) | Filtration.natural X hX s] =ᵐ[ν]
          fun ω => ∫ a, f a.val ∂Ph (t-s) rate h (observationIn x id (X s ω))) ∧
      (∀ (t : ℝ≥0) (f : Y → ℝ), Measurable f → ∀ C : ℝ≥0, (∀ y, ‖f y‖ ≤ (C : ℝ)) →
        ν[(fun ω => f (Yobs t ω)) | Filtration.natural X hX t] =ᵐ[ν]
          fun ω => ∫ y, f y ∂(Λ (observationIn x id (X t ω))).map (liveYProjection : Live → Y)) := by
  apply InterlacingDiffusions.Stochastic.ScalarStartLaw.actualOneWallUnequalConstructedBrownianCoupling <;> assumption

end OneWallUnequal

section TwoRegularGreaterY

open ScalarTwoRegularSiegmundFamily ContinuousPathHorizon

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {m : ℕ}

variable (B : (Fin (m+1) ⊕ Fin (m+2)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  {a b : ℝ → ℝ} {l u : ℝ} {hlu : l < u}
  {Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l}
  {Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u}
  {Ld : ℝ≥0} {x : Fin (m+1) → ℝ} {y : Fin (m+2) → ℝ}
  (S : GreaterYTwoRegularSourceSetup (P := P)
    (YB := fun i => B (.inr i)) (hYB := fun i => hB (.inr i))
    (ℱ := ℱ) (hYBa := fun i => hBa (.inr i)) (hindY := fun i => hind (.inr i))
    (XB := fun i => B (.inl i)) (hXB := fun i => hB (.inl i))
    (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i)) hlu Dₗ Dᵤ Ld x y)

variable
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hcross : ∀ i j : (Fin (m+1) ⊕ Fin (m+2)), i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
  (hjoint : ∀ i j : (Fin (m+1) ⊕ Fin (m+2)), i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω =>
      (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
  (hInd : ∀ i k, IndepFun (fun ω v => B (.inl i) v ω) (fun ω v => B (.inr k) v ω) P)

local notation "I" => Ioo l u
local notation "weak" => {z : (Fin (m+1) → ℝ) × (Fin (m+2) → ℝ) | greaterYInterlaces z.1 z.2}
local notation "Pair" => interlacingLiveSet weak I I
local notation "Upper" => interiorStrictChamber I (m+1)
local notation "Lower" => interiorStrictChamber I (m+2)
local notation "Kᵞ" => S.scalar.actualGreaterYTwoRegularInteriorLowerKernel (n := m+1)
  hlu hNull Ld S.reflectedLipschitz S.reflectedRegular
local notation "Qh" => S.scalar.actualGreaterYTwoRegularInteriorJointDoob (n := m+1)
  hlu hNull Ld S.reflectedLipschitz S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos
local notation "KYh" => S.scalar.actualGreaterYTwoRegularInteriorLowerDoob (n := m+1)
  hlu hNull Ld S.reflectedLipschitz S.reflectedRegular
local notation "KXh" => actualGreaterYTwoRegularInteriorUpperDoob (E := S.swapped) (n := m+1)
  hNull S.lifetime S.anchor_mem S.normalization_pos
local notation "Λh" => actualGreaterYTwoRegularInteriorNormalizedLink (E := S.swapped) (n := m+1)
local notation "H" => actualGreaterYTwoRegularInteriorNormalizer (n := m+1) S.swapped
local notation "η" => fellerDoobEigenvalue

variable {Ωp : Type*} {mΩp : MeasurableSpace Ωp} (Pp : Measure Ωp) [IsProbabilityMeasure Pp]
  (D : (Fin (m+1) ⊕ Fin (m+2)) → ℝ≥0 → Ωp → ℝ)
  (hD : ∀ i, IsBrownianReal (D i) Pp) (hDm : ∀ i t, Measurable (D i t))
  (hDi : iIndepFun (fun i ω t => D i t ω) Pp)

local notation "V" => ReflectedPathValues (Fin (m+1)) (Fin (m+2))
local notation "Path" => C(ℝ≥0,V)
local notation "Phys" => twoRegularGreaterYBlockLiveSet l u (m+1)
local notation "w" => InterlacingWallIndices.greaterY (m+1)

include hNull hcross hjoint hInd hD hDm hDi in
/-- An actual continuous reflected coupling from the normalized source
fibre. It retains the two original upper pushes and independent upper
Brownian drivers. The position laws and posterior use the original
interior eigenfunction, with the full normalizing fibre integral. -/
theorem _root_.InterlacingDiffusions.Comparator.TwoLevel.greaterYTwoRegularStrictStartCoupling
    (R : ScalarDiffusionRegularOn a b I)
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (x₀ : Upper) (rate : ℝ) (h : Lower → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hNormalizer : ∀ x : Upper, 0 < H h x ∧ H h x < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kᵞ t y = η rate t * h y) :
    ∃ (ν : Measure Path) (hν : IsProbabilityMeasure ν) (z₀ : Pair),
      letI := hν
      HasCanonicalTwoRegularReflectedSDER ν a b l u w ∧
      (∀ s t : ℝ≥0, s ≤ t → Indep
        (MeasurableSpace.comap (fun f : Path =>
          canonicalReflectedDriverVector (f t)-canonicalReflectedDriverVector (f s)) inferInstance)
        (canonicalFiltration s) ν) ∧
      iIndepFun (fun i (f : Path) => (canonicalReflectedDriver i).comp f) ν ∧
      IndepFun (fun f : Path => canonicalReflectedDriverVector.comp f)
        (fun f => canonicalReflectedLowerRow.comp f) ν ∧
      (∀ᵐ f ∂ν, ∀ t : ℝ≥0, (f t).1 ∈ Phys ∧ (f t).1.1 ∈ Upper) ∧
      HasCanonicalGreaterYInteriorCouplingLaws ν z₀ x₀ (Λh h) (Qh rate h) (KXh rate h) (KYh rate h) := by
  exact actualGreaterYTwoRegularContinuousCoupling B hB ℱ hBa hind S hNull hcross hjoint hInd
    Pp D hD hDm hDi R Lb hb x₀ rate h hh hPos hNormalizer hEigen

end TwoRegularGreaterY

end InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open ScalarStartLaw ContinuousPathHorizon
open OneWallLifetimeKernelFamily

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B : ℝ≥0 → Ω₀ → ℝ} {hB : IsBrownianReal B P₀} {ℱ : Filtration ℝ≥0 mΩ₀}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P₀}
  {a b : ℝ → ℝ} {l u : ℝ} {A : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularMixedSiegmundFamily (P := P₀) (hB := hB) (ℱ := ℱ) (hBa := hBa)
    (hind := hind) A)
  {E₁ : ScalarOneWallExhaustion (Ioo l u) false u} {E₂ : ScalarOneWallExhaustion (Ioo l u) true l}
  (X : OneWallLifetimeKernelFamily a b E₁ hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a A.dualDrift E₂ hB ℱ hBa hind)
  (hlu : l < u)
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
  (Y₀ : ScalarTwoRegularSiegmundFamily P₀ B hB ℱ hBa hind (A.swap Dₗ Dᵤ hlu))
  (hNull : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (RY : ScalarDiffusionRegularOn a A.dualDrift (Ioo l u))
  (DY : ScalarRegularEndpointLimits a A.dualDrift (Ioo l u) l)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (LY : ℝ≥0) (hbY : LipschitzOnWith LY A.dualDrift (Ioo l u))
  {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)

variable (X₀ : ScalarTwoRegularSiegmundFamily P₀ B hB ℱ hBa hind A)

local notation "I" => Ioo l u

variable {n : ℕ}

local notation "weak" => {z : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) | equalInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weak I I
local notation "Upper" => interiorStrictChamber I (n+1)
local notation "Physical" => interlacingLiveSet weak (Icc l u) (Ico l u)

variable {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} (P' : Measure Ω') [IsProbabilityMeasure P']
  (B' : (Fin (n+1) ⊕ Fin (n+1)) → ℝ≥0 → Ω' → ℝ) (hB' : ∀ i, IsBrownianReal (B' i) P')
  (hBm : ∀ i t, Measurable (B' i t)) (hBi : iIndepFun (fun i ω t => B' i t ω) P')

local notation "V" => ReflectedPathValues (Fin (n+1)) (Fin (n+1))
local notation "w" => InterlacingWallIndices.equal (n+1)
local notation "Ky" => actualFiniteMixedUpperInteriorKernel Y Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise (m := n+1)
local notation "H" => actualFiniteMixedEqualNormalizer (n := n) R
local notation "Λ" => actualFiniteMixedEqualNormalizedLink (n := n) R
local notation "Qh" => actualFiniteMixedEqualJointDoobKernel (n := n)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
local notation "Kh" => actualFiniteMixedEqualUpperDoobKernel (n := n) X hlu Dᵤ hNull R L hb hρ hNoise X₀
local notation "Kyh" => actualFiniteMixedEqualLowerDoobKernel (n := n)
  Y hlu Dₗ Dᵤ Y₀ hNull RY DY LY hbY hρ hNoise

include F hB' hBm hBi in
/-- The actual finite mixed source coupling with its strict initial
fibre law, original reflected equation, and normalized Doob laws. -/
theorem _root_.InterlacingDiffusions.Comparator.TwoLevel.finiteMixedEqualStrictStartCoupling
    (x : Upper) (rate : ℝ) (h : Upper → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Ky t y = fellerDoobEigenvalue rate t * h y)
    (hH : ∀ x' : Upper, 0 < H h x' ∧ H h x' < ∞) :
    ∃ (ν : Measure C(ℝ≥0,V)) (hν : IsProbabilityMeasure ν) (z₀ : Live),
      letI := hν
      HasCanonicalTwoRegularReflectedSDER ν a b l u w ∧
      (∀ s t : ℝ≥0, s ≤ t → Indep
        (MeasurableSpace.comap (fun f : C(ℝ≥0,V) =>
          canonicalReflectedDriverVector (f t) - canonicalReflectedDriverVector (f s)) inferInstance)
        (canonicalFiltration s) ν) ∧
      iIndepFun (fun i (f : C(ℝ≥0,V)) => (canonicalReflectedDriver i).comp f) ν ∧
      IndepFun (fun f : C(ℝ≥0,V) => canonicalReflectedDriverVector.comp f)
        (fun f => canonicalReflectedLowerRow.comp f) ν ∧
      (∀ᵐ f ∂ν, ∀ t : ℝ≥0, (f t).1 ∈ Physical ∧ (f t).1.1 ∈ interiorStrictChamber (Ioc l u) (n+1)) ∧
      HasCanonicalEqualInteriorCouplingLaws ν z₀ x (Λ h) (Qh rate h) (Kh rate h) (Kyh rate h) := by
  exact actualFiniteMixedEqualContinuousCoupling F X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY
    hρ hNoise X₀ P' B' hB' hBm hBi x rate h hh hPosFin hEigen hH

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

end
