import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerNonregularSiegmund
import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallFellerSiegmund
import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedSiegmund
import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularBlockSign

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open ScalarTwoRegularSiegmundFamily

section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}

theorem _root_.InterlacingDiffusions.Comparator.Scalar.nonregularDualCDF
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
    (G : LifetimeScalarKernelFamily a (fun z => deriv a z - b z) E hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {k q : ℝ} (hk : 0 < k) (hq : q ∈ I)
    (hL : scalarFellerLowerSigma a b I c k q = ⊤ ∨ scalarFellerLowerN a b I c k q = ⊤)
    (hU : scalarFellerUpperSigma a b I c k q = ⊤ ∨ scalarFellerUpperN a b I c k q = ⊤)
    (x y : I) (t : ℝ≥0) :
    ((F.interior x).absorbedLaw t).real (Iic (y.val : EReal)) =
      ((G.interior y).absorbedLaw t).real (Ici (x.val : EReal)) := by
  exact lifetime_absorbed_siegmund_of_nonregular_feller_ends F G R hc hnull hk hq hL hU x y t

end

section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall x y : ℝ}
  {E : ScalarOneWallExhaustion I isLower wall} {J : ScalarInteriorExhaustion I y}

theorem _root_.InterlacingDiffusions.Comparator.Scalar.oneRegularDualCDF
    (X : ScalarOneWallFamily P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b E (fun _ => x))
    (Y : ScalarInteriorFamily P B hB ℱ hBa hind a (fun z => deriv a z - b z) J)
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {c k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
    (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q = ⊤
        else scalarFellerLowerSigma a b I c k q = ⊤) ∨
      (if isLower then scalarFellerUpperN a b I c k q = ⊤ else scalarFellerLowerN a b I c k q = ⊤))
    (hx : x ∈ I) (hy : y ∈ I) (t : ℝ≥0) :
    (X.absorbedLaw t).real (Iic (y : EReal)) = (Y.absorbedLaw t).real (Ici (x : EReal)) := by
  exact regularReflecting_absorbed_siegmund_of_opposite_nonregular_noYW X Y R D hnull hc hk hq hEnd hx hy t

end

section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularMixedSiegmundFamily (P := P) (hB := hB) (ℱ := ℱ) (hBa := hBa) (hind := hind) E)


theorem _root_.InterlacingDiffusions.Comparator.Scalar.mixedRegularDualCDF (hlu : l < u) (x y : Ioo l u) (reflectLower : Bool) (t : ℝ≥0) :
    (Measure.map ((F.primal ⟨x.val,Ioo_subset_Icc_self x.property⟩).mixedPath reflectLower t) P).real (Iic y.val) =
      (Measure.map ((F.dual ⟨y.val,Ioo_subset_Icc_self y.property⟩).mixedPath (!reflectLower) t) P).real (Ici x.val) := by
  exact ScalarTwoRegularMixedSiegmundFamily.cdf F hlu x y reflectLower t

end

section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB ℱ hBa hind)
  (hc : c ∈ Ioo l u)

local notation "I" => Ioo l u
local notation "J" => Icc l u
local notation "p" => F.reflectedLebesgueDensity hlu hNull Lb hb R
local notation "Q" => F.reflectedClosedRealCDF hlu
local notation "Rd" => (dualInteriorRegular (E := E))
local notation "kd" => (1 / (E.diffusion c * 1))
local notation "hkhat" => one_div_pos.mpr (mul_pos (E.regular.positive c (mem_univ c)) one_pos)
local notation "phat" => actualLifetimeRegularDensity G Rd hNull hc hkhat
local notation "mhat" => scalarScaleDensity a b c 1

theorem _root_.InterlacingDiffusions.Comparator.Scalar.twoRegularBlockPositive {nx ny m : ℕ}
    (r : Fin m ≃ Fin nx ⊕ Fin ny) {t : ℝ≥0} (ht : 0 < t)
    (x xp : Fin nx → ℝ) (y yp : Fin ny → ℝ)
    (hx : ∀ i, x i ∈ I) (hxp : ∀ i, xp i ∈ I)
    (hy : ∀ j, y j ∈ I) (hyp : ∀ j, yp j ∈ I)
    (hStart : StrictMono (Sum.elim x y ∘ r)) (hTerminal : StrictMono (Sum.elim xp yp ∘ r)) :
    0 ≤ diffusionBlockDensity (fun i j => flowRankShift (fun z => (r.symm z).val) (.inl i) (.inr j))
      (p t) (Q t) (phat t) mhat x xp y yp := by
  exact ScalarTwoRegularSiegmundFamily.actualTwoRegularBlockDensity_nonneg_strict F hlu hNull Lb hb R G hc r ht x xp y yp hx hxp hy hyp hStart hTerminal

end

end InterlacingDiffusions.Stochastic.ScalarStartLaw
