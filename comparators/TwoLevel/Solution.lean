import InterlacingDiffusions.Stochastic.GreaterYDoobContinuousCoupling
import InterlacingDiffusions.Stochastic.RandomInitialEqualContinuousCoupling
import InterlacingDiffusions.Stochastic.RandomInitialUnequalContinuousCoupling
import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedFixedGreaterYSourceLaw
import InterlacingDiffusions.Kernel.MarkovFunctions
import InterlacingDiffusions.Kernel.RandomInitialKilledDoob
import InterlacingDiffusions.Stochastic.CanonicalGreaterYInteriorCoupling
import InterlacingDiffusions.Stochastic.RandomInitialEqualFibreProductBasis
import InterlacingDiffusions.Stochastic.RandomInitialUnequalBasis
import InterlacingDiffusions.Stochastic.ReflectedCouplingCanonicalObservations
import InterlacingDiffusions.Stochastic.ReflectedCouplingCanonicalSDER
import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerYDoob
import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualGreaterYNormalizedKernel
import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedPredeathSystem

/-! The Section 2 statements for actual two-level laws. The three
carriers have an extra upper coordinate, equal row sizes, or an extra
lower coordinate, respectively. -/

open Set Filter Function MeasureTheory ProbabilityTheory Matrix TopologicalSpace
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

section KilledLaw

variable {Ω Ω₀ : Type*} {mΩ : MeasurableSpace Ω} {m₀ : MeasurableSpace Ω₀}
  {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E₀ : ScalarInteriorExhaustion I c}
  (F₀ : LifetimeScalarKernelFamily a b E₀ hB₀ ℱ₀ hBa₀ hind₀)
  (G₀ : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E₀ hB₀ ℱ₀ hBa₀ hind₀)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull₀ : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k) {n : ℕ}

section Unequal

variable (B : (Fin (n+2) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  (z : UnequalInitialLive I (n+1))

local notation "K" => actualUnequalFellerBlockKernel (n := n+1) F₀ G₀ R hNull₀ hc hk

variable (S : SuppliedPredeathSystem P B hB ℱ hBa hind a b (InterlacingWallIndices.unequal (n+1))
    (fun i => (⟨z.val.1 i,z.property.2.2.1 i⟩ : I)) (fun _ => z.val.2))
  {v : ℝ} (hv : v ∈ I)
  (hLower : scalarFellerLowerSigma a b I c k v = ⊤)
  (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
  (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
  (hInd : ∀ i j, IndepFun (fun ω t => B (.inl i) t ω) (fun ω t => B (.inr j) t ω) P)
  (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
  (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
  (Lb Ly Kσ : ℝ≥0) (hb : LipschitzOnWith Lb b I)
  (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
  {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
    (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (Kσ : ℝ)*ρ |s-r|)

include hv hLower hUpper hNull hInd hcross hjoint hb hyb hρ hnoise

/-- Proposition 2.9 for a supplied unequal reflected system. -/
theorem _root_.InterlacingDiffusions.Comparator.TwoLevel.unequalKilledLaw (t : ℝ≥0) :
    nnrealKilledCarrierMeasure P z S.observation S.lifetime t = K t z := by
  apply InterlacingDiffusions.Stochastic.ScalarStartLaw.suppliedFixedUnequal_killedLaw_eq_block_of_nonregular_BC <;> assumption

end Unequal

section Equal

variable (B : (Fin (n+1) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  (z : EqualInitialLive I (n+1))

local notation "K" => actualEqualFellerBlockKernel (n := n+1) F₀ G₀ R hNull₀ hc hk

variable (S : SuppliedPredeathSystem P B hB ℱ hBa hind a b (InterlacingWallIndices.equal (n+1))
    (fun i => (⟨z.val.1 i,z.property.2.2.1 i⟩ : I)) (fun _ => z.val.2))
  {v : ℝ} (hv : v ∈ I)
  (hLower : scalarFellerLowerN a b I c k v = ⊤)
  (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
  (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
  (hInd : ∀ i j, IndepFun (fun ω t => B (.inl i) t ω) (fun ω t => B (.inr j) t ω) P)
  (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
  (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
  (Lb Ly Kσ : ℝ≥0) (hb : LipschitzOnWith Lb b I)
  (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
  {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
    (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (Kσ : ℝ)*ρ |s-r|)

include hv hLower hUpper hNull hInd hcross hjoint hb hyb hρ hnoise

/-- Proposition 2.13 for a supplied equal reflected system. -/
theorem _root_.InterlacingDiffusions.Comparator.TwoLevel.equalKilledLaw (t : ℝ≥0) :
    nnrealKilledCarrierMeasure P z S.observation S.lifetime t = K t z := by
  apply InterlacingDiffusions.Stochastic.ScalarStartLaw.suppliedFixedEqual_killedLaw_eq_block_of_nonregular_BC <;> assumption

end Equal

section GreaterY

variable (B : (Fin (n+1) ⊕ Fin (n+2)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  (z : GreaterYInitialLive I (n+1))

local notation "K" => actualGreaterYFellerBlockKernel (n := n+1) F₀ G₀ R hNull₀ hc hk

variable (S : SuppliedPredeathSystem P B hB ℱ hBa hind a b (InterlacingWallIndices.greaterY (n+1))
    (fun i => (⟨z.val.1 i,z.property.2.2.1 i⟩ : I)) (fun _ => z.val.2))
  {v : ℝ} (hv : v ∈ I)
  (hLower : scalarFellerLowerN a b I c k v = ⊤)
  (hUpper : scalarFellerUpperN a b I c k v = ⊤)
  (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
  (hInd : ∀ i j, IndepFun (fun ω t => B (.inl i) t ω) (fun ω t => B (.inr j) t ω) P)
  (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
  (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
  (Lb Ly Kσ : ℝ≥0) (hb : LipschitzOnWith Lb b I)
  (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
  {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
    (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (Kσ : ℝ)*ρ |s-r|)

include hv hLower hUpper hNull hInd hcross hjoint hb hyb hρ hnoise

/-- Fixed-time killed law with an extra lower coordinate. -/
theorem _root_.InterlacingDiffusions.Comparator.TwoLevel.greaterYKilledLaw (t : ℝ≥0) :
    nnrealKilledCarrierMeasure P z S.observation S.lifetime t = K t z := by
  apply InterlacingDiffusions.Stochastic.ScalarStartLaw.suppliedFixedGreaterY_killedLaw_eq_block_of_both_primalN <;> assumption

end GreaterY

end KilledLaw

section LowerProjection

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c v : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "kd" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "Khat" => actualFellerKMKernel G R.dual hNull hc kd

section Unequal

variable {n : ℕ}
local notation "weak" => {z : (Fin (n+1) → ℝ) × (Fin n → ℝ) | unequalInterlaces z.1 z.2}
local notation "Ψ" => liveYProjectionKernel weak I I

/-- Proposition 2.15 on the unequal live carrier. -/
theorem _root_.InterlacingDiffusions.Comparator.TwoLevel.unequalLowerProjection {v : ℝ} (hv : v ∈ I)
    (hl : scalarFellerLowerSigma a b I c k v = ⊤)
    (hu : scalarFellerUpperSigma a b I c k v = ⊤) (t : ℝ≥0) :
    Ψ ∘ₖ actualUnequalFellerBlockKernel F G R hNull hc hk t = Khat t ∘ₖ Ψ := by
  apply InterlacingDiffusions.Stochastic.ScalarStartLaw.actualUnequalFellerBlockKernel_project_y <;> assumption

end Unequal

section Equal

variable {n : ℕ}
local notation "weak" => {z : (Fin n → ℝ) × (Fin n → ℝ) | equalInterlaces z.1 z.2}
local notation "Ψ" => liveYProjectionKernel weak I I

/-- Proposition 2.15 on the equal live carrier. -/
theorem _root_.InterlacingDiffusions.Comparator.TwoLevel.equalLowerProjection {v : ℝ} (hv : v ∈ I)
    (hl : scalarFellerLowerN a b I c k v = ⊤)
    (hu : scalarFellerUpperSigma a b I c k v = ⊤) (t : ℝ≥0) :
    Ψ ∘ₖ actualEqualFellerBlockKernel F G R hNull hc hk t = Khat t ∘ₖ Ψ := by
  apply InterlacingDiffusions.Stochastic.ScalarStartLaw.actualEqualFellerBlockKernel_project_y <;> assumption

end Equal

section GreaterY

variable (hv : v ∈ I)
variable {n : ℕ}
local notation "weak" => {z : (Fin n → ℝ) × (Fin (n+1) → ℝ) | greaterYInterlaces z.1 z.2}
local notation "Q" => actualGreaterYFellerBlockKernel (n := n) F G R hNull hc hk
local notation "Π" => liveYProjectionKernel weak I I
local notation "Kh" => actualFellerKMKernel (n := n+1) G R.dual hNull hc kd

include hv in
/-- Projection onto the collision-killed lower law with an extra lower coordinate. -/
theorem _root_.InterlacingDiffusions.Comparator.TwoLevel.greaterYLowerProjection
    (hL : scalarFellerLowerN a b I c k v = ⊤) (hU : scalarFellerUpperN a b I c k v = ⊤)
    (t : ℝ≥0) : Π ∘ₖ Q t = Kh t ∘ₖ Π := by
  apply InterlacingDiffusions.Stochastic.ScalarStartLaw.actualGreaterYFellerBlockKernel_project_y <;> assumption

end GreaterY

end LowerProjection

section WeightedIntertwining

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c v : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z - b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "w" => actualPhysicalDualSpeed I a b c k

/-- The unequal positive-kernel intertwining with the actual dual-speed weight. -/
theorem _root_.InterlacingDiffusions.Comparator.TwoLevel.unequalWeightedIntertwining {n : ℕ}
    (hv : v ∈ I) (hL : scalarFellerLowerSigma a b I c k v = ⊤)
    (hU : scalarFellerUpperSigma a b I c k v = ⊤) (t : ℝ≥0) :
    let weak : Set ((Fin (n+1) → ℝ) × (Fin n → ℝ)) := {z | unequalInterlaces z.1 z.2}
    let rank : Matrix (Fin (n+1)) (Fin n) ℝ := fun i j => if i.val ≤ j.val then 1 else 0
    let Q := actualFellerBlockKernel F G R hNull hc hk weak rank (isClosed_unequalInterlacing n) t
    let K := actualFellerKMKernel (n := n+1) F R hNull hc hk t
    let L := physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing n) w
    L ∘ₖ K = Q ∘ₖ L := by
  apply InterlacingDiffusions.Stochastic.ScalarStartLaw.actualFellerUnequalWeightedKernel_intertwining <;> assumption

/-- The equal positive-kernel intertwining with the actual dual-speed weight. -/
theorem _root_.InterlacingDiffusions.Comparator.TwoLevel.equalWeightedIntertwining {n : ℕ}
    (hv : v ∈ I) (hL : scalarFellerLowerN a b I c k v = ⊤)
    (hU : scalarFellerUpperSigma a b I c k v = ⊤) (t : ℝ≥0) :
    let weak : Set ((Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)) := {z | equalInterlaces z.1 z.2}
    let rank : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j => if i.val < j.val then 1 else 0
    let Q := actualFellerBlockKernel F G R hNull hc hk weak rank (isClosed_equalInterlacing (n+1)) t
    let K := actualFellerKMKernel (n := n+1) F R hNull hc hk t
    let L := physicalWeightedFibreKernel R.isOpen (isClosed_equalInterlacing (n+1))
      (actualPhysicalDualSpeed I a b c k)
    L ∘ₖ K = Q ∘ₖ L := by
  apply InterlacingDiffusions.Stochastic.ScalarStartLaw.actualFellerEqualWeightedKernel_intertwining <;> assumption

section GreaterY

local notation "speed" => actualPhysicalDualSpeed I a b c k

variable {n : ℕ}
local notation "X" => Fin (n+1) → ℝ
local notation "Y" => Fin (n+2) → ℝ
local notation "Pair" => X × Y
local notation "relation" => {z : Pair | greaterYInterlaces z.1 z.2}
local notation "hw" => isClosed_greaterYInterlacing (n+1)
local notation "Q" => actualGreaterYFellerBlockKernel (n := n+1) F G R hNull hc hk
local notation "K" => actualFellerKMKernel (n := n+1) F R hNull hc hk
local notation "Λ₀" => physicalWeightedFibreKernel R.isOpen hw speed

/-- The positive-kernel intertwining with the larger lower row. -/
theorem _root_.InterlacingDiffusions.Comparator.TwoLevel.greaterYWeightedIntertwining
    (hv : v ∈ I) (hL : scalarFellerLowerN a b I c k v = ⊤) (hU : scalarFellerUpperN a b I c k v = ⊤)
    (t : ℝ≥0) : Λ₀ ∘ₖ K t = Q t ∘ₖ Λ₀ := by
  apply InterlacingDiffusions.Stochastic.ScalarStartLaw.actualFellerGreaterYWeightedKernel_intertwining <;> assumption

end GreaterY

end WeightedIntertwining

section UnequalStrictStartCoupling

variable {Ω₀ Ω : Type*} {m₀ : MeasurableSpace Ω₀} {mΩ : MeasurableSpace Ω}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F₀ : LifetimeScalarKernelFamily a b E hB₀ ℱ₀ hBa₀ hind₀)
  (G₀ : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E hB₀ ℱ₀ hBa₀ hind₀)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  {n : ℕ}
  (P : Measure Ω) [IsProbabilityMeasure P]
  (D : (Fin (n+2) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ)
  (hD : ∀ i, IsBrownianReal (D i) P)
  (hDm : ∀ i t, Measurable (D i t))
  (hDi : iIndepFun (fun i ω t => D i t ω) P)

local notation "Xset" => interiorStrictChamber I (n+2)
local notation "Yset" => interiorStrictChamber I (n+1)
local notation "S" => UnequalInitialLive I (n+1)
local notation "speed" => actualPhysicalDualSpeed I a b c k
local notation "hfSpeed" => actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k)
local notation "L" => physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing (n+1)) speed
local notation "pKilled" => actualUnequalFellerBlockKernel (n := n+1) F₀ G₀ R hNull hc hk
local notation "yKilled" => actualFellerKMKernel (n := n+1) G₀ R.dual hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))

variable (x : interiorStrictChamber I (n+2)) (rate : ℝ)
  (h : interiorStrictChamber I (n+1) → ℝ≥0∞)
local notation "hPair" => h ∘ (liveYProjection : S → Yset)
local notation "H" => kernelNormalizer L hPair
local notation "η" => fellerDoobEigenvalue rate

open ContinuousPathHorizon
local notation "V" => ReflectedPathValues (Fin (n+2)) (Fin (n+1))

include hD hDi in
/-- Theorem 2.19 for the unequal nonregular endpoint configuration. -/
theorem _root_.InterlacingDiffusions.Comparator.TwoLevel.unequalStrictStartCoupling
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    (Lb Ly K : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|)
    (hh : Measurable h) (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂yKilled t y = η t * h y)
    (hH : ∀ x', 0 < H x' ∧ H x' < ∞) :
    let μ := StrictUnequalInitialFibre.measure (x := x) R.isOpen R.ordConnected hfSpeed hPair
    let Ξ := InitialProductSpace μ P
    let Pj := (Measure.prod μ P).completion
    let ℱj := initialProductCompleteFiltration μ P (driverVectorNaturalFiltration D hDm)
    let DL := D ∘ Sum.inr
    let ℱL := initialProductCompleteFiltration μ P
      (driverVectorNaturalFiltration DL (fun i => hDm (.inr i)))
    let XB (i : Fin (n+2)) (t : ℝ≥0) (ω : Ξ) := D (.inl i) t ω.2
    let z₀ := StrictUnequalInitialFibre.pair R.ordConnected (StrictUnequalInitialFibre.midpoint x)
    letI : IsProbabilityMeasure μ := StrictUnequalInitialFibre.isProbabilityMeasure_measure
      (x := x) R.isOpen R.ordConnected (measurable_actualPhysicalDualSpeed R hc k) hfSpeed
      hPair (hh.comp measurable_liveYProjection) (hH x)
    letI : IsProbabilityMeasure Pj := completion_probability (Measure.prod μ P)
    ∃ (C : UnequalCouplingBasis Pj ℱj ℱL XB a b x (fun ω => ω.1.val) pKilled)
      (ν : Measure C(ℝ≥0,V)) (F : ∀ m : ℕ, Ξ → ContinuousPathHorizon.Segment V m),
      let W := reflectedPathValues C.observation C.lowerPush C.upperPush XB
      let Q (m : ℕ) := nnrealKilledRandomInitialDoobMeasure Pj z₀
        C.observation C.lifetime hPair η (m : ℝ≥0)
      let Xobs (t : ℝ≥0) (f : C(ℝ≥0,V)) := observationIn x (fun z : V => z.1.1) (f t)
      let Yobs (t : ℝ≥0) (f : C(ℝ≥0,V)) :=
        observationIn (liveYProjection z₀) (fun z : V => z.1.2) (f t)
      let Jobs (t : ℝ≥0) (f : C(ℝ≥0,V)) := observationIn z₀ (fun z : V => z.1) (f t)
      ∃ hν : IsProbabilityMeasure ν,
      letI := hν
      letI := physicalWeightedFibreKernel_isSFinite R.isOpen (isClosed_unequalInterlacing (n+1)) hfSpeed
      letI (d : ℝ≥0) : IsFiniteKernel (pKilled d) :=
        actualUnequalFellerBlockKernel_isFinite F₀ G₀ R hNull hc hk hv hLower hUpper d
      HasCanonicalReflectedSDER ν a b I (InterlacingWallIndices.unequal (n+1)) ∧
      (∀ s t : ℝ≥0, s ≤ t → Indep
        (MeasurableSpace.comap (fun f : C(ℝ≥0,V) => (f t).2.2.2 - (f s).2.2.2) inferInstance)
        (canonicalFiltration (E := V) s) ν) ∧
      iIndepFun (fun (i : Fin (n+2)) (f : C(ℝ≥0,V)) => (canonicalReflectedDriver i).comp f) ν ∧
      IndepFun (fun f : C(ℝ≥0,V) => canonicalReflectedDriverVector.comp f)
        (fun f => canonicalReflectedLowerRow.comp f) ν ∧
      (∀ᵐ f ∂ν, ∀ t : ℝ≥0, unequalInterlaces (f t).1.1 (f t).1.2 ∧ StrictMono (f t).1.2) ∧
      (∀ m : ℕ, Measurable[ℱj (m : ℝ≥0)] (F m)) ∧
      (∀ᵐ ω ∂Pj, ∀ m : ℕ, ((m : ℝ≥0) : WithTop ℝ≥0) < C.lifetime ω →
        ∀ t : Iic (m : ℝ≥0), F m ω t = W t ω) ∧
      (∀ m, ν.map (ContinuousPathHorizon.restrict m) = (Q m).map (F m)) ∧
      (∀ᵐ f ∂ν, ∀ t : ℝ≥0, (Xobs t f).val = (f t).1.1) ∧
      (∀ᵐ f ∂ν, ∀ t : ℝ≥0, (Yobs t f).val = (f t).1.2 ∧ (Jobs t f).val = (f t).1) ∧
      ν.map (Xobs 0) = Measure.dirac x ∧
      ν.map (Yobs 0) = Pj.map (liveYProjection ∘ liveCarrierPath z₀ C.observation 0) ∧
      ν.map (Jobs 0) = normalizedLink L hPair ∘ₘ Measure.dirac x ∧
      (∃ (M : MarkovTransitionFamily S) (hJ : ∀ t, StronglyMeasurable (Jobs t)),
        (∀ s t, M.kernel s t = hTransform (pKilled (t-s)) (η (t-s)) hPair) ∧
        HasNaturalMarkovProperty ν Jobs hJ M) ∧
      (∃ (M : MarkovTransitionFamily Xset) (hX : ∀ t, StronglyMeasurable (Xobs t)),
        (∀ s t, M.kernel s t = actualFellerKMDoobKernel F₀ R hNull hc hk (t-s) (η (t-s)) H) ∧
        HasNaturalMarkovProperty ν Xobs hX M) ∧
      (∃ (M : MarkovTransitionFamily Yset) (hY : ∀ t, StronglyMeasurable (Yobs t)),
        (∀ s t, M.kernel s t = actualFellerKMDoobKernel G₀ R.dual hNull hc
          (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) (t-s) (η (t-s)) h) ∧
        HasNaturalMarkovProperty ν Yobs hY M) := by
  apply InterlacingDiffusions.Stochastic.ScalarStartLaw.actualFellerUnequalContinuousCoupling_nonregular_BC <;> assumption

end UnequalStrictStartCoupling

section EqualStrictStartCoupling

variable {Ω₀ Ω : Type*} {m₀ : MeasurableSpace Ω₀} {mΩ : MeasurableSpace Ω}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F₀ : LifetimeScalarKernelFamily a b E hB₀ ℱ₀ hBa₀ hind₀)
  (G₀ : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E hB₀ ℱ₀ hBa₀ hind₀)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  {n : ℕ}
  (P : Measure Ω) [IsProbabilityMeasure P]
  (D : (Fin (n+1) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ)
  (hD : ∀ i, IsBrownianReal (D i) P)
  (hDm : ∀ i t, Measurable (D i t))
  (hDi : iIndepFun (fun i ω t => D i t ω) P)

local notation "Xset" => interiorStrictChamber I (n+1)
local notation "Yset" => interiorStrictChamber I (n+1)
local notation "S" => EqualInitialLive I (n+1)
local notation "speed" => actualPhysicalDualSpeed I a b c k
local notation "hfSpeed" => actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k)
local notation "L" => physicalWeightedFibreKernel R.isOpen (isClosed_equalInterlacing (n+1)) speed
local notation "pKilled" => actualEqualFellerBlockKernel (n := n+1) F₀ G₀ R hNull hc hk
local notation "yKilled" => actualFellerKMKernel (n := n+1) G₀ R.dual hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))

variable (x : interiorStrictChamber I (n+1)) (rate : ℝ)
  (h : interiorStrictChamber I (n+1) → ℝ≥0∞)
local notation "hPair" => h ∘ (liveYProjection : S → Yset)
local notation "H" => kernelNormalizer L hPair
local notation "η" => fellerDoobEigenvalue rate

open ContinuousPathHorizon
local notation "V" => ReflectedPathValues (Fin (n+1)) (Fin (n+1))

include hD hDi in
/-- The equal-size continuous coupling at the nonregular endpoints. -/
theorem _root_.InterlacingDiffusions.Comparator.TwoLevel.equalStrictStartCoupling
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    (Lb Ly K : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|)
    (hh : Measurable h) (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂yKilled t y = η t * h y)
    (hH : ∀ x', 0 < H x' ∧ H x' < ∞) :
    let μ := StrictEqualInitialFibre.measure (x := x) R.isOpen hfSpeed hPair
    let Ξ := InitialProductSpace μ P
    let Pj := (Measure.prod μ P).completion
    let ℱj := initialProductCompleteFiltration μ P (driverVectorNaturalFiltration D hDm)
    let DL := D ∘ Sum.inr
    let ℱL := initialProductCompleteFiltration μ P
      (driverVectorNaturalFiltration DL (fun i => hDm (.inr i)))
    let XB (i : Fin (n+1)) (t : ℝ≥0) (ω : Ξ) := D (.inl i) t ω.2
    letI : IsProbabilityMeasure μ := StrictEqualInitialFibre.isProbabilityMeasure_measure
      (x := x) R.isOpen (measurable_actualPhysicalDualSpeed R hc k) hfSpeed
      hPair (hh.comp measurable_liveYProjection) (hH x)
    letI : IsProbabilityMeasure Pj := completion_probability (Measure.prod μ P)
    ∃ (z₀ : S) (C : EqualCouplingBasis Pj ℱj ℱL XB a b x (fun ω => ω.1.lowerState) z₀ pKilled)
      (ν : Measure C(ℝ≥0,V)) (F : ∀ m : ℕ, Ξ → ContinuousPathHorizon.Segment V m),
      let W := reflectedPathValues C.observation C.lowerPush C.upperPush XB
      let Q (m : ℕ) := nnrealKilledRandomInitialDoobMeasure Pj z₀
        C.observation C.lifetime hPair η (m : ℝ≥0)
      let Xobs (t : ℝ≥0) (f : C(ℝ≥0,V)) := observationIn x (fun z : V => z.1.1) (f t)
      let Yobs (t : ℝ≥0) (f : C(ℝ≥0,V)) :=
        observationIn (liveYProjection z₀) (fun z : V => z.1.2) (f t)
      let Jobs (t : ℝ≥0) (f : C(ℝ≥0,V)) := observationIn z₀ (fun z : V => z.1) (f t)
      ∃ hν : IsProbabilityMeasure ν,
      letI := hν
      letI := physicalWeightedFibreKernel_isSFinite R.isOpen (isClosed_equalInterlacing (n+1)) hfSpeed
      letI (d : ℝ≥0) : IsFiniteKernel (pKilled d) :=
        actualEqualFellerBlockKernel_isFinite F₀ G₀ R hNull hc hk hv hLower hUpper d
      HasCanonicalReflectedSDER ν a b I (InterlacingWallIndices.equal (n+1)) ∧
      (∀ s t : ℝ≥0, s ≤ t → Indep
        (MeasurableSpace.comap (fun f : C(ℝ≥0,V) => (f t).2.2.2 - (f s).2.2.2) inferInstance)
        (canonicalFiltration (E := V) s) ν) ∧
      iIndepFun (fun (i : Fin (n+1)) (f : C(ℝ≥0,V)) => (canonicalReflectedDriver i).comp f) ν ∧
      IndepFun (fun f : C(ℝ≥0,V) => canonicalReflectedDriverVector.comp f)
        (fun f => canonicalReflectedLowerRow.comp f) ν ∧
      (∀ᵐ f ∂ν, ∀ t : ℝ≥0, equalInterlaces (f t).1.1 (f t).1.2 ∧ StrictMono (f t).1.2) ∧
      (∀ m : ℕ, Measurable[ℱj (m : ℝ≥0)] (F m)) ∧
      (∀ᵐ ω ∂Pj, ∀ m : ℕ, ((m : ℝ≥0) : WithTop ℝ≥0) < C.lifetime ω →
        ∀ t : Iic (m : ℝ≥0), F m ω t = W t ω) ∧
      (∀ m, ν.map (ContinuousPathHorizon.restrict m) = (Q m).map (F m)) ∧
      (∀ᵐ f ∂ν, ∀ t : ℝ≥0, (Xobs t f).val = (f t).1.1) ∧
      (∀ᵐ f ∂ν, ∀ t : ℝ≥0, (Yobs t f).val = (f t).1.2 ∧ (Jobs t f).val = (f t).1) ∧
      ν.map (Xobs 0) = Measure.dirac x ∧
      ν.map (Yobs 0) = Pj.map (liveYProjection ∘ liveCarrierPath z₀ C.observation 0) ∧
      ν.map (Jobs 0) = normalizedLink L hPair ∘ₘ Measure.dirac x ∧
      (∃ (M : MarkovTransitionFamily S) (hJ : ∀ t, StronglyMeasurable (Jobs t)),
        (∀ s t, M.kernel s t = hTransform (pKilled (t-s)) (η (t-s)) hPair) ∧
        HasNaturalMarkovProperty ν Jobs hJ M) ∧
      (∃ (M : MarkovTransitionFamily Xset) (hX : ∀ t, StronglyMeasurable (Xobs t)),
        (∀ s t, M.kernel s t = actualFellerKMDoobKernel F₀ R hNull hc hk (t-s) (η (t-s)) H) ∧
        HasNaturalMarkovProperty ν Xobs hX M) ∧
      (∃ (M : MarkovTransitionFamily Yset) (hY : ∀ t, StronglyMeasurable (Yobs t)),
        (∀ s t, M.kernel s t = actualFellerKMDoobKernel G₀ R.dual hNull hc
          (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) (t-s) (η (t-s)) h) ∧
        HasNaturalMarkovProperty ν Yobs hY M) := by
  apply InterlacingDiffusions.Stochastic.ScalarStartLaw.actualFellerEqualContinuousCoupling_nonregular_BC <;> assumption

end EqualStrictStartCoupling

section GreaterYStrictStartCoupling

variable {Ω₀ Ω : Type*} {m₀ : MeasurableSpace Ω₀} {mΩ : MeasurableSpace Ω}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F₀ : LifetimeScalarKernelFamily a b E hB₀ ℱ₀ hBa₀ hind₀)
  (G₀ : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E hB₀ ℱ₀ hBa₀ hind₀)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  {n : ℕ}
  (P : Measure Ω) [IsProbabilityMeasure P]
  (D : (Fin (n+1) ⊕ Fin (n+2)) → ℝ≥0 → Ω → ℝ)
  (hD : ∀ i, IsBrownianReal (D i) P)
  (hDm : ∀ i t, Measurable (D i t))
  (hDi : iIndepFun (fun i ω t => D i t ω) P)


open ContinuousPathHorizon
local notation "Upper" => interiorStrictChamber I (n+1)
local notation "Lower" => interiorStrictChamber I (n+2)
local notation "Live" => GreaterYInitialLive I (n+1)
local notation "V" => ReflectedPathValues (Fin (n+1)) (Fin (n+2))
local notation "w" => InterlacingWallIndices.greaterY (n+1)
local notation "weak" => {z : (Fin (n+1) → ℝ) × (Fin (n+2) → ℝ) | greaterYInterlaces z.1 z.2}
local notation "kD" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "Ky" => actualFellerKMKernel (n := n+2) G₀ R.dual hNull hc kD
local notation "H" => actualGreaterYNormalizer (n := n) (c := c) (k := k) R
local notation "Λ" => actualGreaterYNormalizedLink (n := n) (c := c) (k := k) R
local notation "Qh" => actualGreaterYJointDoobKernel (n := n) F₀ G₀ R hNull hc hk
local notation "Kh" => fun rate h t => actualFellerKMDoobKernel F₀ R hNull hc hk t
  (fellerDoobEigenvalue rate t) (H h)
local notation "Kyh" => fun rate h t => actualFellerKMDoobKernel G₀ R.dual hNull hc kD t
  (fellerDoobEigenvalue rate t) h

include hD hDm hDi in
/-- The continuous coupling with an extra lower coordinate and natural or exit primal endpoints. -/
theorem _root_.InterlacingDiffusions.Comparator.TwoLevel.greaterYStrictStartCoupling
    {v : ℝ} (hv : v ∈ I)
    (hL : scalarFellerLowerN a b I c k v = ⊤)
    (hU : scalarFellerUpperN a b I c k v = ⊤)
    (Lb Ly K : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|)
    (x : Upper) (rate : ℝ) (h : Lower → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Ky t y = fellerDoobEigenvalue rate t * h y)
    (hH : ∀ x' : Upper, 0 < H h x' ∧ H h x' < ∞) :
    ∃ (ν : Measure C(ℝ≥0,V)) (hν : IsProbabilityMeasure ν) (z₀ : Live),
      letI := hν
      HasCanonicalReflectedSDER ν a b I w ∧
      (∀ s t : ℝ≥0, s ≤ t → Indep
        (MeasurableSpace.comap (fun f : C(ℝ≥0,V) =>
          canonicalReflectedDriverVector (f t) - canonicalReflectedDriverVector (f s)) inferInstance)
        (canonicalFiltration s) ν) ∧
      iIndepFun (fun i (f : C(ℝ≥0,V)) => (canonicalReflectedDriver i).comp f) ν ∧
      IndepFun (fun f : C(ℝ≥0,V) => canonicalReflectedDriverVector.comp f)
        (fun f => canonicalReflectedLowerRow.comp f) ν ∧
      (∀ᵐ f ∂ν, ∀ t : ℝ≥0,
        (f t).1 ∈ interlacingLiveSet weak I I ∧ (f t).1.1 ∈ Upper) ∧
      HasCanonicalGreaterYInteriorCouplingLaws ν z₀ x (Λ h) (Qh rate h) (Kh rate h) (Kyh rate h) := by
  exact actualGreaterYContinuousCoupling_of_both_primalN F₀ G₀ R hNull hc hk
    P D hD hDm hDi hv hL hU Lb Ly K hb hyb hρ hnoise x rate h hh hPosFin hEigen hH

end GreaterYStrictStartCoupling

end

end InterlacingDiffusions.Stochastic.ScalarStartLaw
