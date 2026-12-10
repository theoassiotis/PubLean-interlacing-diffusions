import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualSpectralGroundDoob
import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpectralCanonicalTwoRegular
import InterlacingDiffusions.Stochastic.ScalarStartLaw.WeightedEigenfunctionRecursionTwoRegular

/-! Spectral application statements from Section 3 of arXiv:1607.07182v3. -/

set_option autoImplicit false
noncomputable section

section

set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "μ" => scalarSpeedMeasure a b I c k
local notation "q" => actualLifetimeRegularSpeedDensity F R hNull hc hk
local notation "K" => actualLifetimeRegularKMMeasure F R hNull hc hk
local notation "L" => actualFellerKMKernel F R hNull hc hk

/-- Corollary 3.37 for the actual scalar lifetime family and its supplied Hilbert eigenbasis. -/
theorem actualLifetimeSpectralDeterminant_is_ground_state {n : ℕ}
    (e : HilbertBasis ℕ ℂ (Lp ℂ 2 μ)) (φ : ℕ → ℝ → ℝ) (lam : ℕ → ℝ)
    (hlam : StrictMono lam) (hφ : ∀ j, ContinuousOn (φ j) I)
    (hRep : ∀ j, (fun y => e j y) =ᵐ[μ] fun y => (φ j y : ℂ))
    (hEigen : ∀ j (t : ℝ≥0), 0 < t →
      actualLifetimeL2Operator F R (fun N _ hN => hNull N hN) hc hk t (e j) =
        (Real.exp (-lam j*(t : ℝ)) : ℂ) • e j) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      let H (x : Fin n → ℝ) := s*spectralDeterminant (fun i : Fin n => φ i.val) x
      let ν := orderedSpectralMeasure μ n
      let ρ (t : ℝ≥0) := Real.exp (-(∑ i : Fin n, lam i.val)*(t : ℝ))
      ∃ hL2 : MemLp H 2 ν,
        (∀ x ∈ interiorStrictChamber I n, 0 < H x) ∧
        (∫ y, (H y)^2 ∂ν) = 1 ∧
        (∀ (t : ℝ≥0) (x : interiorStrictChamber I n),
          Integrable (fun y : interiorStrictChamber I n => H y.val) (L t x) ∧
          (∫ y : interiorStrictChamber I n, H y.val ∂L t x) = ρ t*H x.val) ∧
        ∀ (t : ℝ≥0), 0 < t →
          ∃ A : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν,
            (∀ f : Lp ℝ 2 ν, A f =ᵐ[ν] fun x => ∫ y, f y ∂K t x) ∧
            A (hL2.toLp H) = ρ t • hL2.toLp H ∧
            ‖A‖ = ρ t ∧ spectralRadius ℝ A = ENNReal.ofReal (ρ t) := by
  exact InterlacingDiffusions.Stochastic.ScalarStartLaw.actualLifetimeSpectralDeterminant_is_ground_state F R hNull hc hk e φ lam hlam hφ hRep hEigen

end InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications

end

section

set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "μ" => scalarSpeedMeasure a b I c k
local notation "p" => actualLifetimeRegularDensity F R hNull hc hk
local notation "L" => actualFellerKMKernel F R hNull hc hk
local notation "Doob" => actualFellerKMDoobKernel F R hNull hc hk

/-- The conservative first-mode Doob kernel and literal spectral density from Section 3.9. -/
theorem actualFellerKMDoobKernel_spectral_ground_state {n : ℕ}
    (e : HilbertBasis ℕ ℂ (Lp ℂ 2 μ)) (φ : ℕ → ℝ → ℝ) (lam : ℕ → ℝ)
    (hlam : StrictMono lam) (hφ : ∀ j, ContinuousOn (φ j) I)
    (hRep : ∀ j, (fun y => e j y) =ᵐ[μ] fun y => (φ j y : ℂ))
    (hEigen : ∀ j (t : ℝ≥0), 0 < t →
      actualLifetimeL2Operator F R (fun N _ hN => hNull N hN) hc hk t (e j) =
        (Real.exp (-lam j*(t : ℝ)) : ℂ) • e j) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      let D := interiorStrictChamber I n
      let H := spectralDeterminant (fun i : Fin n => φ i.val)
      let S := ∑ i : Fin n, lam i.val
      let h (y : D) := ENNReal.ofReal (s*H y.val)
      let Dh (t : ℝ≥0) := Doob t (fellerDoobEigenvalue (-S) t) h
      Measurable h ∧ (∀ x : D, 0 < h x ∧ h x < ∞) ∧
      Dh 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (Dh t)) ∧
      (∀ u v, Dh (u+v) = Dh v ∘ₖ Dh u) ∧
      ∀ (t : ℝ≥0), 0 < t → ∀ x : D,
        Measure.map Subtype.val (Dh t x) =
          (volume.restrict D).withDensity (fun y => ENNReal.ofReal
            (Real.exp (S*(t : ℝ)) * (H y/H x.val)*determinantKernel (p t) x.val y)) := by
  exact InterlacingDiffusions.Stochastic.ScalarStartLaw.actualFellerKMDoobKernel_spectral_ground_state F R hNull hc hk e φ lam hlam hφ hRep hEigen

end InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications

end

section


set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option quotPrecheck false

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications

open ScalarTwoRegularSiegmundFamily TwoRegularJointRandomStage

attribute [local instance] constructedScalarMeasure_probability

variable {a b : ℝ → ℝ} {l u : ℝ} {n : ℕ}
  (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l < u)
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (Ly : ℝ≥0) (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) (Ioo l u))

local notation "I" => Ioo l u
local notation "c" => ((l+u)/2)
local notation "hc" => (show c ∈ I from ⟨by linarith,by linarith⟩)
local notation "C" => canonicalTwoRegularFamilies R hlu Dₗ Dᵤ hc
local notation "F" => TwoRegularCanonicalFamilies.primal C
local notation "G" => TwoRegularCanonicalFamilies.dual C
local notation "hNull" => constructedScalarFiltration_null_initial
local notation "η" => fellerDoobEigenvalue
local notation "H" => actualTwoRegularUnequalNormalizer a b l u c n
local notation "K" => (F).actualTwoRegularInteriorUpperKernel (n := n) hlu hNull L hb R
local notation "KFin" => (F).actualTwoRegularInteriorUpperKernel_isFinite (n := n) hlu hNull L hb R

include Ly hyb in

/-- The constructed two-regular branch of Proposition 3.39. -/
theorem actualTwoRegularSpectralConstructedCoupling
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (a s)-Real.sqrt (a r))^2 ≤ ρ |s-r|)
    (φ : Fin (n+2) → ℝ → ℝ) (rate : Fin (n+2) → ℝ)
    (hφ : ∀ j, ContDiffOn ℝ (n+1 : ℕ) (φ j) I)
    (hφ₂ : ∀ j : Fin (n+1), ContDiffOn ℝ 2 (φ j.succ) I)
    (hφM : ∀ j : Fin (n+1), Measurable (φ j.succ))
    (hφL2 : ∀ j : Fin (n+1), MemLp (φ j.succ) 2 (scalarSpeedMeasure a b I c 1))
    (hGen : ∀ j : Fin (n+1), EqOn (scalarDiffusionGenerator a b (φ j.succ))
      (fun y => -rate j.succ * φ j.succ y) I)
    (hScalar : ∀ (j : Fin (n+1)) (t : ℝ≥0) (x : ℝ), x ∈ I →
      (∫ y, φ j.succ y ∂(F).ambientReflectedTimeKernel hlu hNull L hb t x) =
        Real.exp (-rate j.succ*(t:ℝ)) * φ j.succ x)
    (hECT : PositiveECTOn φ I) {d : ℝ} (hd : 0 < d) (hFirst : EqOn (φ 0) (fun _ => d) I)
    (hRateZero : rate 0 = 0) (x : interiorStrictChamber I (n+2)) :
    let h : interiorStrictChamber I (n+1) → ℝ≥0∞ := actualDualSpectralWeight a b c 1 φ
    let r := -(∑ j : Fin (n+1), rate j.succ)
    ActualTwoRegularUnequalContinuousCoupling F hlu hNull L hb R G hc x r h ∧
      ∀ t : ℝ≥0, letI := KFin t
        hTransform (K t) (η r t) (H h) =
          hTransform (K t) (η (-(∑ j, rate j)) t) (actualPrimalSpectralWeight φ) := by
  exact InterlacingDiffusions.Stochastic.ScalarStartLaw.actualTwoRegularSpectralConstructedCoupling R hlu Dₗ Dᵤ L hb Ly hyb hρ hNoise φ rate hφ hφ₂ hφM hφL2 hGen hScalar hECT hd hFirst hRateZero x

end InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications

end

section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s≤t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b h : ℝ → ℝ} {l u c k : ℝ}
  (M : TwoRegularWeightedRecursionModel P B hB ℱ hBa hind a b l u c)
  (N : TwoRegularWeightedRecursionModel P B hB ℱ hBa hind a (scalarHTransformDrift a b h) l u c)
  (hh : ContDiffOn ℝ 1 h (Ioo l u)) (hpos : ∀ x∈Ioo l u, 0<h x) (hk : 0<k) {n : ℕ}

include M N hh hpos hk in

/-- One exact step of Proposition 3.40 for two regular walls, retaining the source scale conversion. -/
theorem weightedEigenfunctionRecursion_twoRegular
    (w : Fin (n+1) → ℝ → ℝ) (hw : ∀ i, ContDiffOn ℝ (n-i.val : ℕ) (w i) (Ioo l u))
    (hOld : ∀ y, StrictMono y → (∀ i, y i∈Ioo l u) → 0<weightedDet w c y)
    (rate : ℝ) (hEigen : ∀ t y, ∫⁻ y', weightedChamberEigenfunction w c y' ∂N.lower n t y=
      fellerDoobEigenvalue rate t*weightedChamberEigenfunction w c y)
    (hNorm : ∀ x, 0<N.normalizer n (weightedChamberEigenfunction w c) x ∧
      N.normalizer n (weightedChamberEigenfunction w c) x<∞)
    (η : ℝ≥0 → ℝ) (law : ScalarDoobDensityLaw (Ioo l u) M.density N.density η h) :
    let updated := weightedRecursionWeights h (transformedDualSpeed h (scalarScaleDensity a b c k)) w
    (∀ x : interiorStrictChamber (Ioo l u) (n+2), weightedChamberEigenfunction updated c x=
      (ENNReal.ofReal (k/(h c)^2))^(n+1)*
        (scalarChamberFactor h x*N.normalizer n (weightedChamberEigenfunction w c) x)) ∧
    (∀ t x, ∫⁻ x', weightedChamberEigenfunction updated c x' ∂M.upper n t x=
      ((ENNReal.ofReal (η t))^(n+2)*fellerDoobEigenvalue rate t)*weightedChamberEigenfunction updated c x) ∧
    ∀ x : interiorStrictChamber (Ioo l u) (n+2), 0<weightedChamberEigenfunction updated c x ∧
      weightedChamberEigenfunction updated c x<∞ := by
  exact InterlacingDiffusions.Stochastic.ScalarStartLaw.weightedEigenfunctionRecursion_twoRegular M N hh hpos hk w hw hOld rate hEigen hNorm η law

end InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications

end
