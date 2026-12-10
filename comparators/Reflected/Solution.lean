import InterlacingDiffusions.Stochastic.ReflectedYWLifetimeExistence
import InterlacingDiffusions.Stochastic.YamadaWatanabeLifetime

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ComparatorReflected

theorem predeathExistence {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (b σ : ℝ → ℝ) (Lb M : ℝ≥0) (hb : LipschitzWith Lb b) (hσ : Continuous σ)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ x y : ℝ, x ≠ y → (σ x - σ y)^2 ≤ (K : ℝ) * ρ |x-y|)
    (ξ : Ω → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ)
    (l u : Ω → C(ℝ≥0, ℝ))
    (hl : Adapted ℱ (fun t ω => l ω t)) (hu : Adapted ℱ (fun t ω => u ω t))
    (hgap : ∀ ω, l ω 0 < u ω 0)
    (hinitL : ∀ ω, l ω 0 ≤ ξ ω) (hinitU : ∀ ω, ξ ω ≤ u ω 0)
    (hinitBound : ∀ ω, ‖l ω 0‖ + ‖u ω 0‖ ≤ (M : ℝ)) :
    Nonempty (ReflectedYWLifetimeSolution P B hB ℱ hBa hind σ b M ξ l u) := by
  exact exists_reflected_yw_wall_lifetime hB ℱ hBa hind hnull b σ Lb M hb hσ
    hρ K hnoise ξ hξa l u hl hu hgap hinitL hinitU hinitBound

section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {b : ℝ → ℝ} {D₀ : Set ℝ} {l u : Ω → C(ℝ≥0, ℝ)}

theorem predeathUniqueness {a ρ : ℝ → ℝ}
    (S R : ReflectedWallLifetimeSolution P B hB ℱ hBa hind (fun x => Real.sqrt (2*a x)) b D₀ l u)
    (hl : Adapted ℱ (fun t ω => l ω t)) (hu : Adapted ℱ (fun t ω => u ω t))
    (_ha : ∀ x ∈ D₀, 0 ≤ a x) (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ x ∈ D₀, ∀ y ∈ D₀, x ≠ y →
      (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)
    (L : ℝ≥0) (hb : LipschitzOnWith L b D₀) (h0 : S.path 0 =ᵐ[P] R.path 0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < reflectedWallTouch l u ω →
      S.path t ω = R.path t ω := by
  exact reflected_sqrt_two_wall_touch_pathwise_unique S R hl hu _ha hρ hnoise L hb h0

end

end InterlacingDiffusions.Stochastic.ComparatorReflected
