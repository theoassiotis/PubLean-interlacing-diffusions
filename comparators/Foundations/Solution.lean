import Foundations.Definitions
import InterlacingDiffusions.BrownianLink
import InterlacingDiffusions.Kernel.HTransform
import InterlacingDiffusions.Kernel.IntertwinedEntranceLaw

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace InterlacingComparator

theorem vandermondeFibre {n : ℕ} (x : Fin (n + 1) → ℝ) (hx : StrictMono x) :
    (∫ y in lowerFibre x, (Matrix.vandermonde y).det) =
      (Matrix.vandermonde x).det / (n.factorial : ℝ) := by
  exact InterlacingDiffusions.integral_vandermonde_fibre x hx

theorem brownianFibreProbability {n : ℕ} (x : Fin (n + 1) → ℝ) (hx : StrictMono x) :
    IsProbabilityMeasure (brownianFibreLaw x) := by
  exact InterlacingDiffusions.isProbabilityMeasure_brownianMeasure x hx

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

theorem upperEigenintegral (P : Kernel A A) (Q : Kernel B B) (L : Kernel A B)
    {h : B → ℝ≥0∞} (hh : Measurable h) (c : ℝ≥0∞)
    (heigen : ∀ y, ∫⁻ z, h z ∂Q y = c * h y)
    (hintertwine : L ∘ₖ P = Q ∘ₖ L) (x : A) :
    ∫⁻ z, normalizer L h z ∂P x = c * normalizer L h x := by
  exact InterlacingDiffusions.kernelNormalizer_eigen_of_intertwining P Q L hh c heigen hintertwine x

theorem normalizedDoob (P : Kernel A A) (Q : Kernel B B) (L : Kernel A B)
    [IsSFiniteKernel P] [IsSFiniteKernel Q] [IsSFiniteKernel L]
    {h : B → ℝ≥0∞} (hh : Measurable h)
    (hposfin : ∀ y, 0 < h y ∧ h y < ∞)
    (hH : ∀ x, 0 < normalizer L h x ∧ normalizer L h x < ∞)
    {c : ℝ≥0∞} (hc : 0 < c ∧ c < ∞)
    (heigen : ∀ y, ∫⁻ z, h z ∂Q y = c * h y)
    (hintertwine : L ∘ₖ P = Q ∘ₖ L) :
    IsMarkovKernel (normalizedFibre L h) ∧
      IsMarkovKernel (tilted P c (normalizer L h)) ∧
      IsMarkovKernel (tilted Q c h) ∧
      normalizedFibre L h ∘ₖ tilted P c (normalizer L h) =
        tilted Q c h ∘ₖ normalizedFibre L h := by
  exact InterlacingDiffusions.normalizedLink_hTransform P Q L hh hposfin hH hc heigen hintertwine

theorem transportEntrance
    (P : ℝ≥0 → Kernel A A) (Q : ℝ≥0 → Kernel B B)
    [∀ t, IsSFiniteKernel (P t)] [∀ t, IsSFiniteKernel (Q t)]
    (μ : ℝ≥0 → Measure A)
    (hμ : ∀ s t, 0 < s → 0 < t → P t ∘ₘ μ s = μ (s + t))
    (L : Kernel A B) [IsSFiniteKernel L]
    (hInt : ∀ t > 0, L ∘ₖ P t = Q t ∘ₖ L) :
    ∀ s t : ℝ≥0, 0 < s → 0 < t → Q t ∘ₘ (L ∘ₘ μ s) = L ∘ₘ μ (s + t) := by
  exact InterlacingDiffusions.IsKernelEntranceLaw.comp_intertwining hμ L hInt

end InterlacingComparator
