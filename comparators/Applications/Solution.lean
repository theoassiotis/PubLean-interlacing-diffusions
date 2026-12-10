import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonProposition34
import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelSingleRowNonregular
import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelSingleRowOneRegular
import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelSingleRowTwoRegular
import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgePropositions
import InterlacingDiffusions.Analysis.AppendixEntranceDensity

/-! Section 3, Section 4 and Appendix 6 of arXiv:1607.07182v3. -/

set_option autoImplicit false
noncomputable section

section

set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications

open InterlacingDiffusions.Analysis InterlacingDiffusions.Multilevel
  ScalarTwoRegularSiegmundFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a b : ℝ → ℝ} {I : Set ℝ}
  {ℱ : Filtration ℝ≥0 mΩ}

universe u₀

variable {Ω₀ : Type u₀} {m₀ : MeasurableSpace Ω₀}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}

variable {B : ∀ n, Fin (n+1) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ n i, IsBrownianReal (B n i) μ}
  {hBa : ∀ n i, StronglyAdapted ℱ (B n i)}
  {hind : ∀ n i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B n i t ω-B n i s ω) inferInstance) (ℱ s) μ}

/-- Proposition 3.1 with two or more rows from the original scalar
kernel and the literal adjacent kernel compatibilities (33)–(34). -/
theorem proposition31_of_source
    (z : ∀ n, GTInteriorRow I n)
    (K : ∀ n, MarkovTransitionFamily (GTInteriorRow I n))
    (link : ∀ n, Kernel (GTInteriorRow I (n+1)) (GTInteriorRow I n)) [∀ n, IsMarkovKernel (link n)]
    (ξ : ∀ n, Ω → GTInteriorRow I n) (C : ℕ → MultilevelUpperCoefficients) (N : ℕ) (hN : 0 < N)
    {a₀ b₀ : ℝ → ℝ} (R₀ : ScalarDiffusionRegularOn a₀ b₀ I)
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[ℱ 0] A)
    (base : GTPhysicalBottomSource (B 0 0) (hB 0 0) ℱ (hBa 0 0) (hind 0 0) R₀ hNull (z 0) (K 0))
    (R : ∀ n < N, GTSourceRowRegularity I (C n))
    (rows : ∀ n (hn : n < N), GTLiteralSourceAdjacent (hB₀ := hB₀) (hBa₀ := hBa₀) (hind₀ := hind₀)
      K link C n (R n hn))
    (hξ : ∀ n, Measurable[ℱ 0] (ξ n))
    (ν : Measure (GTInteriorRow I N)) [IsProbabilityMeasure ν]
    (hInit : μ.map (fun ω => (ξ N ω,lowerRowsAt (fun n _ => ξ n) 0 N ω)) = ν ⊗ₘ lowerRowsLink link N)
    (hDriverInd : iIndepFun (fun (i : Σ j : Fin (N+1), Fin (j.val+1)) ω t => B i.1.val i.2 t ω) μ)
    (hInitialDrivers : IndepFun (fun ω => (ξ N ω,lowerRowsAt (fun n _ => ξ n) 0 N ω))
      (fun ω (i : Σ j : Fin (N+1), Fin (j.val+1)) t => B i.1.val i.2 t ω) μ)
    (X LP UP : ∀ n, ℝ≥0 → Ω → GTPhysicalRow n)
    (S : GTSuppliedArray (B := B) (hB := hB) (hBa := hBa) (hind := hind) ξ C N a₀ b₀ X LP UP) :
    GTProposition31Conclusion (μ := μ) z K link N ν X
      (fun n t => ((S.adapted n t).mono (ℱ.le t))) := by
  exact InterlacingDiffusions.Stochastic.ScalarStartLaw.proposition31_of_source (B := B) (hB := hB) (hBa := hBa) (hind := hind)
    (hB₀ := hB₀) (hBa₀ := hBa₀) (hind₀ := hind₀)
    z K link ξ C N hN R₀ hNull base R rows hξ ν hInit hDriverInd hInitialDrivers X LP UP S

end InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications

end

section

set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications

open ContinuousPathHorizon

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) μ}
  {a b : ℝ → ℝ} {I : Set ℝ} {c k v : ℝ} {D : ScalarInteriorExhaustion I c}

/-- Proposition 3.1 when the only row has two inaccessible endpoints.
The scalar lifetime and the supplied physical equation use (R) and the
actual Feller boundary conditions. -/
theorem proposition31_single_row_nonregular
    (F : LifetimeScalarKernelFamily a b D hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
    (hL : scalarFellerLowerSigma a b I c k v = ⊤)
    (hU : scalarFellerUpperSigma a b I c k v = ⊤)
    (hNull : ∀ A : Set Ω, MeasurableSet A → μ A = 0 → MeasurableSet[ℱ 0] A)
    (z : ∀ n, GTInteriorRow I n)
    (K : ∀ n, MarkovTransitionFamily (GTInteriorRow I n))
    (hK : ∀ s t, s ≤ t → (K 0).kernel s t = scalarBottomRowKernel (F.interiorTransition R (t-s)))
    (link : ∀ n, Kernel (GTInteriorRow I (n+1)) (GTInteriorRow I n))
    (ν : Measure (GTInteriorRow I 0))
    (X : ∀ n, ℝ≥0 → Ω → GTPhysicalRow n) (hX : ∀ n t, StronglyMeasurable (X n t))
    (hXa : StronglyAdapted ℱ (X 0))
    (ξ : Ω → I) (hξ : Measurable[ℱ 0] ξ)
    (hInit : ∀ᵐ ω ∂μ, X 0 0 ω 0 = (ξ ω).val)
    (hStart : μ.map (gtObserve z X 0 0) = ν)
    (hEq : ∀ T : ℝ≥0, ∃ U : UnreflectedPrefixEquation μ B hB ℱ hBa hind
      (fun r => Real.sqrt (2*a r)) b (fun _ => T),
      ∀ᵐ ω ∂μ, ∀ t ≤ T, U.path t ω = X 0 t ω 0) :
    GTProposition31Conclusion (μ := μ) z K link 0 ν X hX := by
  exact InterlacingDiffusions.Stochastic.ScalarStartLaw.proposition31_single_row_nonregular F R hc hk hv hL hU hNull z K hK link ν X hX hXa ξ hξ hInit hStart hEq

end InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications

end

section

set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications

open ContinuousPathHorizon InterlacingDiffusions.Analysis OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) μ}
  {a b : ℝ → ℝ} {I : Set ℝ} {side : Bool} {wall c k v : ℝ}
  {E : ScalarOneWallExhaustion I side wall}

set_option maxHeartbeats 1800000 in
/-- Proposition 3.1 for a single row with one finite reflecting
endpoint and one inaccessible endpoint. The original scalar equation
gives the actual earlier-event restart without a YW premise. -/
theorem proposition31_single_row_oneRegular
    (F : OneWallLifetimeKernelFamily a b E hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[ℱ 0] A)
    (hSide : ∀ y ∈ I, if side then wall < y else y < wall)
    (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
    (hSigma : if side then scalarFellerUpperSigma a b I c k v = ⊤
      else scalarFellerLowerSigma a b I c k v = ⊤)
    (z : ∀ n, GTInteriorRow I n)
    (K : ∀ n, MarkovTransitionFamily (GTInteriorRow I n))
    (hK : ∀ s t, s ≤ t → (K 0).kernel s t =
      (F.physicalBottomTransitions R D hNull hc hk hv hSigma ⟨(z 0).val 0,(z 0).property.2 0⟩).kernel s t)
    (link : ∀ n, Kernel (GTInteriorRow I (n+1)) (GTInteriorRow I n))
    (ν : Measure (GTInteriorRow I 0))
    (X : ∀ n, ℝ≥0 → Ω → GTPhysicalRow n) (hX : ∀ n t, StronglyMeasurable (X n t))
    (hXa : StronglyAdapted ℱ (X 0))
    (hXc : ∀ᵐ ω ∂μ, Continuous (fun t => X 0 t ω))
    (hXi : ∀ᵐ ω ∂μ, X 0 0 ω 0 ∈ I)
    (hState : ∀ᵐ ω ∂μ, ∀ t, X 0 t ω 0 ∈ insert wall I)
    (hStart : μ.map (gtObserve z X 0 0) = ν)
    (hEq : ∀ T : ℝ≥0, ∃ U : OneWallPrefixEquation μ B hB ℱ hBa hind (fun r => Real.sqrt (2*a r)) b
      side (scalarConstantWall wall) (fun _ => T), ∀ᵐ ω ∂μ, ∀ t ≤ T, U.path t ω = X 0 t ω 0) :
    GTProposition31Conclusion (μ := μ) z K link 0 ν X hX := by
  exact InterlacingDiffusions.Stochastic.ScalarStartLaw.proposition31_single_row_oneRegular F R D hNull hSide hc hk hv hSigma z K hK link ν X hX hXa hXc hXi hState hStart hEq

end InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications

end

section

set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications

open ScalarTwoRegularSiegmundFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) μ}
  {a b : ℝ → ℝ} {l u : ℝ} {D : ScalarTwoRegularExtension a b l u}

/-- Proposition 3.1 when the only row reflects at both finite regular
endpoints. Natural-scale restart applies to the supplied physical
equation with the original coefficients and both fixed walls. -/
theorem proposition31_single_row_twoRegular
    (F : ScalarTwoRegularSiegmundFamily μ B hB ℱ hBa hind D) (hlu : l < u)
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[ℱ 0] A)
    (z : ∀ n, GTInteriorRow (Ioo l u) n)
    (K : ∀ n, MarkovTransitionFamily (GTInteriorRow (Ioo l u) n))
    (hK : ∀ s t, s ≤ t → (K 0).kernel s t =
      (F.physicalBottomTransitions hlu hNull ⟨(z 0).val 0,(z 0).property.2 0⟩).kernel s t)
    (link : ∀ n, Kernel (GTInteriorRow (Ioo l u) (n+1)) (GTInteriorRow (Ioo l u) n))
    (ν : Measure (GTInteriorRow (Ioo l u) 0))
    (X : ∀ n, ℝ≥0 → Ω → GTPhysicalRow n) (hX : ∀ n t, StronglyMeasurable (X n t))
    (hXa : StronglyAdapted ℱ (X 0))
    (hXi : ∀ᵐ ω ∂μ, X 0 0 ω 0 ∈ Ioo l u)
    (hStart : μ.map (gtObserve z X 0 0) = ν)
    (hEq : ∀ T : ℝ≥0, ∃ U : FixedWallPrefixEquation μ B hB ℱ hBa hind
      (fun r => Real.sqrt (2*a r)) b l u T,
      ∀ᵐ ω ∂μ, ∀ t ≤ T, U.path t ω = X 0 t ω 0) :
    GTProposition31Conclusion (μ := μ) z K link 0 ν X hX := by
  exact InterlacingDiffusions.Stochastic.ScalarStartLaw.proposition31_single_row_twoRegular F hlu hNull z K hK link ν X hX hXa hXi hStart hEq

end InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications

end

section


open Set Filter MeasureTheory ProbabilityTheory
open InterlacingDiffusions.Reflection InterlacingDiffusions.Analysis
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianGTCoalescence.ComparatorApplications

/-- Proposition 3.4, with the printed common origin translated by
an arbitrary constant. In particular `c = 0` is the source statement. -/
theorem proposition34 (N : ℕ) (c : ℝ) : Nonempty (BrownianDysonArrayProposition34 N c) := by
  exact InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianGTCoalescence.proposition34 N c

end InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianGTCoalescence.ComparatorApplications

end

section

set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications

attribute [local instance] constructedBrownianDriverMeasure_probability

variable {n : ℕ} {a₀ a₁ a₂ b₀ b₁ : ℝ} {I : Set ℝ} {c : ℝ}
  (D : ActualEdgeSourceData n a₀ a₁ a₂ b₀ b₁ I c) (v : I)

local notation "a" => edgeQuadraticDiffusion a₀ a₁ a₂
local notation "d" => (edgeSourceRankDrift a₁ a₂ b₀ b₁ : Fin (n+1) → ℝ → ℝ)
local notation "P₄" => constructedBrownianDriverMeasure (Fin (n+1))
local notation "ℱ₄" => constructedBrownianDriverFiltration (Fin (n+1))
local notation "C₄" => constructedBrownianDrivers_contract (Fin (n+1))
local notation "X₄" => ActualEdgeChain C₄.1 C₄.2.1 C₄.2.2.1 I a d
local notation "q₄" => fun side => edgeDeterminant (fun i => edgeScalarEntryBySide side I (D.density i))

include v in
/-- Propositions 4.1 and 4.2 of arXiv:1607.07182v3. The right edge
(`false`) uses (52) and (53), and the left edge (`true`) uses (56) and
(57). On the weak edge chamber the transition has the literal density
after any positive lag. For the constructed original-driver SDER this
kernel gives the earlier-filtration transitions and the natural Markov law. -/
theorem propositions41_42
    (hL : ∀ i : Fin (n+1), scalarFellerLowerSigma a (d i) I c 1 v.val = ⊤)
    (hU : ∀ i : Fin (n+1), scalarFellerUpperSigma a (d i) I c 1 v.val = ⊤)
    (side : Bool)
    (x : Fin (n+1) → ℝ) (hx : x ∈ edgeWeakInterior side I) :
    ∃ W : X₄ side (fun _ => x), ∃ M : MarkovTransitionFamily (Fin (n+1) → ℝ),
      (∀ s t : ℝ≥0, s < t → ∀ w ∈ edgeWeakInterior side I,
        M.kernel s t w = (volume.restrict (edgeStrictInterior side I)).withDensity
          (fun y => ENNReal.ofReal (q₄ side (t-s : ℝ≥0) w y))) ∧
      (∀ T : ℝ≥0, 0 < T →
        (∀ y ∈ edgeStrictInterior side I, 0 ≤ q₄ side T x y) ∧
          (P₄).map (W.path T) = (volume.restrict (edgeStrictInterior side I)).withDensity
            (fun y => ENNReal.ofReal (q₄ side T x y))) ∧
      HasNaturalMarkovProperty P₄ W.path (fun t => (W.adapted t).mono ((ℱ₄).le t)) M ∧
      ∀ s t : ℝ≥0, s ≤ t → ∀ A, MeasurableSet[ℱ₄ s] A →
        ((P₄).restrict A).map (W.path t) = M.kernel s t ∘ₘ ((P₄).restrict A).map (W.path s) := by
  exact InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeSourceData.propositions41_42 D v hL hU side x hx

/-- Same-driver uniqueness for the source edge paths and both original
regulators on their common stochastic basis. -/
theorem sourceEdge_path_push_unique {side : Bool} {x : Fin (n+1) → ℝ}
    (S R : X₄ side (fun _ => x)) (hPositive : ∀ z ∈ I, 0 < a z) :
    ∀ᵐ sample ∂P₄, ∀ t, S.path t sample = R.path t sample ∧
      S.lowerPush t sample = R.lowerPush t sample ∧ S.upperPush t sample = R.upperPush t sample := by
  exact InterlacingDiffusions.Stochastic.ScalarStartLaw.sourceEdge_path_push_unique S R hPositive

include v in
/-- Corollary 4.3 of arXiv:1607.07182v3 in both orientations, for any
original-driver source edge solution on the constructed basis. -/
theorem corollary43
    (hL : ∀ i : Fin (n+1), scalarFellerLowerSigma a (d i) I c 1 v.val = ⊤)
    (hU : ∀ i : Fin (n+1), scalarFellerUpperSigma a (d i) I c 1 v.val = ⊤)
    (side : Bool)
    (x : Fin (n+1) → ℝ) (hx : x ∈ edgeWeakInterior side I) (W : X₄ side (fun _ => x))
    (T : ℝ≥0) (hT : 0 < T) {z : ℝ} (hz : z ∈ I) :
    (P₄).real {sample | if side then z ≤ W.path T sample (Fin.last n)
      else W.path T sample (Fin.last n) ≤ z} = edgeExtremalDeterminant side I D.density T x z := by
  exact InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeSourceData.corollary43 D v hL hU side x hx W T hT hz

end InterlacingDiffusions.Stochastic.ScalarStartLaw.ComparatorApplications

end

section


open Filter Matrix Set
open scoped BigOperators Topology

namespace InterlacingDiffusions.ComparatorApplications

/-- The local derivative formula for the source iterated-integral eigenfunction.
Here `p` is the scalar density at the fixed observation time `t`. -/
theorem appendix_entranceDensity_derivative {n : ℕ} {I : Set ℝ} {c x t rate : ℝ}
    {p : ℝ → ℝ → ℝ} {y : Fin n → ℝ} (hI : IsOpen I) (hIc : OrdConnected I)
    (hc : c ∈ I) (hx : x ∈ I) (hy : ∀ j, y j ∈ I) (w : Fin n → ℝ → ℝ)
    (hw : ∀ i, ContDiffOn ℝ (n - 1 - i.val : ℕ) (w i) I)
    (hwpos : ∀ i, 0 < w i x)
    (hp : ∀ v ∈ I, ContDiffAt ℝ (n - 1 : ℕ) (fun r => p r v) x) :
    let h := Analysis.weightedSystem n w c
    Tendsto (doobDeterminantDensity p h t rate y) (coalescingStarts n x)
      (𝓝 (Real.exp (-rate * t) * evaluationDeterminant h y *
        (derivativeDeterminant (fun j r => p r (y j)) x / derivativeDeterminant h x))) := by
  exact InterlacingDiffusions.appendix_entranceDensity_derivative hI hIc hc hx hy w hw hwpos hp

/-- Both formulas of Lemma 6.2 for the weights of (45).
The scalar density, common factor, and coefficient functions are evaluated
at the fixed observation time `t`. -/
theorem lemma62_of_source {n : ℕ} {I : Set ℝ} {c x t rate : ℝ} {p : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ} {a : ℕ → ℝ → ℝ} {y : Fin n → ℝ}
    (hI : IsOpen I) (hIc : OrdConnected I) (hc : c ∈ I) (hx : x ∈ I)
    (hy : ∀ j, y j ∈ I) (w : Fin n → ℝ → ℝ)
    (hw : ∀ i, ContDiffOn ℝ (n - 1 - i.val : ℕ) (w i) I)
    (hwpos : ∀ i, 0 < w i x)
    (hp : ∀ v ∈ I, ContDiffAt ℝ (n - 1 : ℕ) (fun r => p r v) x)
    (hp0 : ∀ v ∈ I, 0 < p x v) (ha : ∀ v ∈ I, HasEntranceTaylor p f a x v) :
    let h := Analysis.weightedSystem n w c
    let coefficient := Real.exp (-rate * t) * f x ^ n * coalescenceFactorials n /
      derivativeDeterminant h x
    Tendsto (doobDeterminantDensity p h t rate y) (coalescingStarts n x)
      (𝓝 (coefficient * evaluationDeterminant h y *
        (of fun i j : Fin n => a i.val (y j)).det * ∏ j, p x (y j))) ∧
    (∀ b : ℕ → ℝ, (∀ m v, v ∈ I → a m v = v ^ m * b m) →
      Tendsto (doobDeterminantDensity p h t rate y) (coalescingStarts n x)
        (𝓝 ((coefficient * ∏ i : Fin n, b i.val) *
          evaluationDeterminant h y * vandermonde y * ∏ j, p x (y j)))) := by
  exact InterlacingDiffusions.lemma62_of_source hI hIc hc hx hy w hw hwpos hp hp0 ha

end InterlacingDiffusions.ComparatorApplications

end
