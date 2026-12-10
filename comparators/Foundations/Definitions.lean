import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.WithDensity

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InterlacingComparator

/-- The weak lower fibre between successive upper coordinates. -/
def lowerFibre {n : ℕ} (x : Fin (n + 1) → ℝ) : Set (Fin n → ℝ) :=
  Set.Icc (fun i => x i.castSucc) (fun i => x i.succ)

/-- The Brownian Gibbs law with the factorial in Proposition 3.2. -/
def brownianFibreLaw {n : ℕ} (x : Fin (n + 1) → ℝ) : Measure (Fin n → ℝ) :=
  (volume.restrict (lowerFibre x)).withDensity fun y =>
    ENNReal.ofReal ((n.factorial : ℝ) * (Matrix.vandermonde y).det / (Matrix.vandermonde x).det)

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

/-- The actual integral against the unnormalized link. -/
def normalizer (L : Kernel A B) (h : B → ℝ≥0∞) (x : A) : ℝ≥0∞ :=
  ∫⁻ y, h y ∂L x

def normalizedFibre (L : Kernel A B) [IsSFiniteKernel L]
    (h : B → ℝ≥0∞) : Kernel A B :=
  L.withDensity fun x y => h y / normalizer L h x

/-- The scalar c is the actual eigenvalue at the selected time. -/
def tilted (K : Kernel A A) [IsSFiniteKernel K]
    (c : ℝ≥0∞) (h : A → ℝ≥0∞) : Kernel A A :=
  K.withDensity fun x y => c⁻¹ * h y / h x

end InterlacingComparator
