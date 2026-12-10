import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualCoincidenceSDER
import InterlacingDiffusions.Kernel.CoalescingDoobEntrance
import InterlacingDiffusions.Stochastic.PositiveTimePositionKernel
import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedConfluentEntrance
import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualFullRestartKernel
import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedFirstLowerFibre
import InterlacingDiffusions.Stochastic.PositiveTimeCenteredPathLaw

/-! The original finite mixed equal-size SDER at a common upper start. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 150000
set_option Elab.async false

open Set Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open ScalarStartLaw ContinuousPathHorizon PositiveTimePathLaw

local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {A : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularMixedSiegmundFamily (P := P) (hB := hB) (ℱ := ℱ) (hBa := hBa)
    (hind := hind) A)
  {E₁ : ScalarOneWallExhaustion (Ioo l u) false u}
  {E₂ : ScalarOneWallExhaustion (Ioo l u) true l}
  (X : OneWallLifetimeKernelFamily a b E₁ hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a A.dualDrift E₂ hB ℱ hBa hind)
  (hlu : l < u)
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
  (Y₀ : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind (A.swap Dₗ Dᵤ hlu))
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (RY : ScalarDiffusionRegularOn a A.dualDrift (Ioo l u))
  (DY : ScalarRegularEndpointLimits a A.dualDrift (Ioo l u) l)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (LY : ℝ≥0) (hbY : LipschitzOnWith LY A.dualDrift (Ioo l u))
  {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (X₀ : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind A)
  {n : ℕ}

local notation "I" => Ioo l u
local notation "Row" => Fin (n+2) → ℝ
local notation "Pair" => Row × Row
local notation "Live" => interlacingLiveSet {z : Pair | equalInterlaces z.1 z.2} I I
local notation "Xi" => interiorStrictChamber I (n+2)
local notation "Kdual" => Y.actualFiniteMixedUpperInteriorKernel (m := n+2)
  Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise
local notation "H" => actualFiniteMixedEqualNormalizer (n := n+1) R
local notation "Λ" => actualFiniteMixedEqualNormalizedLink (n := n+1) R
local notation "J" => actualFiniteMixedEqualJointDoobKernel (n := n+1)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
local notation "η" => fellerDoobEigenvalue
local notation "Physical" => interlacingLiveSet {z : Pair | equalInterlaces z.1 z.2} (Icc l u) (Ico l u)
local notation "UpperPhysical" => interiorStrictChamber (Ioc l u) (n+2)
local notation "scalarP" => X.actualFiniteMixedDensity X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
local notation "density" => X.finiteMixedConfluentScalarDensity X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
local notation "ref" => interiorChamberReferenceMeasure (n := n+2) volume I


local notation "Values" => ReflectedPathValues (Fin (n+2)) (Fin (n+2))
local notation "FullPath" => C(ℝ≥0,Values)
local notation "wall" => InterlacingWallIndices.equal (n+2)

include F in
/-- The mixed finite determinant entrance gives the original
upper SDER at a common upper start, with both regulators starting at zero.
The lower first coordinate has the genuine continuous Wronskian cut law. -/
theorem _root_.InterlacingDiffusions.Comparator.TwoLevel.finiteMixedEqualCoincidenceSDER
    {Cd : ℝ≥0} (hDual : LipschitzOnWith Cd (fun z => deriv a z-b z) I)
    (rate : ℝ) (h : Xi → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η rate t * h y)
    (hH : ∀ x : Xi, 0 < H h x ∧ H h x < ∞)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) (g : Fin (n+2) → ℝ → ℝ)
    (hg : ∀ j, ContDiffAt ℝ ((n+2)-1 : ℕ) (g j) x₀)
    (hW : derivativeDeterminant g x₀ ≠ 0)
    (hJet : ∀ t > 0, ∀ y ∈ I, ContDiffAt ℝ ((n+2)-1 : ℕ) (fun z => scalarP t z y) x₀)
    (hDet : ∀ x : Xi, ENNReal.ofReal (evaluationDeterminant g x.val) = H h x)
    (xRef : Xi) (zRef : Live) :
    let ν := confluentDoobDeterminantMeasure ref density g rate x₀
    (∀ t > 0, IsProbabilityMeasure (ν t)) ∧
    ∃ (P : Measure FullPath) (K : Kernel Xi FullPath) (M : MarkovTransitionFamily Live)
      (q : ProbabilityMeasure ℝ) (hP : IsProbabilityMeasure P) (hK : IsMarkovKernel K),
      letI := hP
      letI := hK
      HasCanonicalTwoRegularReflectedSDER P a b l u wall ∧
      (∀ᵐ p ∂P, p 0 = (((fun _ => x₀),Fin.cases ((p 0).1.2 0) (fun _ => x₀)),0)) ∧
      (∀ᵐ p ∂P, (p 0).1.2 0 ∈ Ioo l x₀) ∧
      (∀ᵐ p ∂P, ∀ t : PositiveTime, (p t.val).1 ∈ Physical ∧ (p t.val).1.1 ∈ UpperPhysical) ∧
      P.map (fun p : FullPath => (p 0).1.2 0) = (q : Measure ℝ) ∧
      (q : Measure ℝ) ≪ volume ∧
      (∀ z ∈ Ioo l x₀, (q : Measure ℝ) (Iic z) =
        ENNReal.ofReal (firstLowerConfluentWronskianRatio g x₀ z)) ∧
      iIndepFun (fun i (p : FullPath) => (canonicalReflectedDriver i).comp p) P ∧
      (∀ s t : ℝ≥0, s ≤ t → Indep
        (MeasurableSpace.comap (fun p : FullPath => (p t).2.2.2-(p s).2.2.2) inferInstance)
        (canonicalFiltration s) P) ∧
      IndepFun (fun p : FullPath => canonicalReflectedDriverVector.comp p)
        (fun p : FullPath => canonicalReflectedLowerRow.comp p) P ∧
      (∀ s t, M.kernel s t = J rate h (t-s)) ∧
      HasEntranceFiniteDimensionalLaws (P.map (fun p : FullPath => puncture (canonicalReflectedPair.comp p)))
        (observe (observationIn zRef id) zRef) (fun t => Λ h ∘ₘ ν t) M ∧
      (∀ x, FiniteMixedEqualRestartRow a b zRef x (Λ h) M (K x)) ∧
      (∀ t : PositiveTime, P.map (shiftCentered t.val) = K ∘ₘ ν t.val) := by
  apply InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily.exists_actualFiniteMixedEqual_coincidence_SDER <;> assumption

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

end
