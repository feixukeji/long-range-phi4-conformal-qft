import ConformalPhi4.Point.MovingRead

/-! 任意锚块的收集与收集后平移。这里不丢权，因为不提取距离增益。 -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
namespace Frame
open EndPoint
variable (F : Frame A g m C B) {n i : ℕ}

open Initial Volume BoxStep
open scoped SchwartzMap
variable {U : PairPlan P} {K T J R M : ℝ} {r l : ℕ} {f : Test} {x : R3}
  {odd : Bool} {b : ℕ → ℝ}
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)
variable {F} (G : Context F U) {j : E3 → ℝ} {X Y : Finset Blk}
  {w : Family A} {a d : ℝ}
  (hw : Volume.Input A (2*P.κ) X w) (hp : Located X j) (ht : mass j ≤ T)
  (hv : RealData (values w)) (ha : 0 ≤ a)
variable {u v z : Data A} (hX : IsPoly P.L 0 X)
  (hf : TestAt x R M f) (hr : R+2 ≤ (r:ℝ))
  (hS : CleanRadius P U.src.CL U.src.cL U.src.er U.src.stepRatio ε)

def siteBase (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (X : Finset Blk) (v : A.V y) :=
  Fill.bare P.L (A.physicalWeight g m n) (A.representative v) X

include F hX in
theorem strip_site (hx : y ∈ X) (v : A.V y)
    (hoff : ∀ Z, Z ≠ {y} → v.val Z = fun _ => 0) (hb : A.combined v ≤ a) (n : ℕ) :
    Stripped A X (contact A g m n X v.val) (siteBase A g m n X v) (fillPrice P X * a) := by
  have H := F.critical
  obtain ⟨k,hk⟩ := H.represents n
  have hw := H.physical_good F.small.1.1 n hX
  have hk' : SupportedOnPolymers P.L 0 (fun X => k X) := by
    rw [hk]; exact stepInputK_supported _ (H.adm n).support
  have hu := H.unit_rates F.small.1.1 n
  rw [← hk] at hu
  have hε := A.S.small.range.1
  have := P.Ap
  have := P.Cp
  have ha := (combined_nn v).trans hb
  have hp := fill_pos P X
  have hc := attachRate_pos P
  have hf : globalCost P.L 0 0 A.S.rg.h (some P.κ) (fun X => A.representative v X) ≠ ⊤ := by
    rw [rep_eq]; exact (Anchored.spec v).field
  have ht : globalCost P.L 0 0 A.S.rg.t none (fun X => A.representative v X) ≠ ⊤ := by
    rw [rep_eq]; exact (Anchored.spec v).star
  have h₁ := Fill.join_bounds hw P.odd hk' (rep_support v) hX (rep_anchor v) A.radius_pos.le
    (.inl rfl) (q := some P.κ) (by simpa using P.κp.le) hf (by unfold unitField; positivity)
    (by linarith [F.units.1]) hu.1 (hX.2 y hx)
  have h₂ := Fill.join_bounds hw P.odd hk' (rep_support v) hX (rep_anchor v) (zero_le_one.trans A.ref_one)
    (.inr rfl) (q := none) (by simp) ht (by unfold unitStar; positivity)
    (by linarith [F.units.2]) hu.2 (hX.2 y hx)
  dsimp only at h₁ h₂
  rw [rep_eq] at h₁ h₂
  have h₃ := contact_support H hX F.small.1.1 n v
  rw [union_eq_left.mpr (singleton_subset_iff.mpr hx),contact_eq (K := k) hk] at h₃
  have h₄ : AtMark A 0 X (siteBase A g m n X v) := Fill.bare_support hw (rep_support v) hX (rep_anchor v)
  rw [contact_eq (K := k) hk]
  refine ⟨⟨hX,h₃,by positivity,mixed_transfer hb h₂.1 h₁.1 hp.le⟩,
    ⟨hX,mark_sub h₃ h₄,by positivity,?_⟩,?_⟩
  · rw [show attachRate P * (fillPrice P X * a) * ε^(1/2:ℝ) =
        (attachRate P * ε^(1/2:ℝ) * fillPrice P X) * a by ring]
    refine mixed_transfer hb ?_ ?_ (by positivity)
    · rw [ENNReal.ofReal_mul (by positivity : 0 ≤ attachRate P * ε^(1/2:ℝ)),mul_assoc]
      exact h₂.2.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (attachRate_le A).2) zero_le)
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ attachRate P * ε^(1/2:ℝ)),mul_assoc]
    exact h₁.2.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (attachRate_le A).1) zero_le)
  intro Y hn
  have he (Z) (hz : Z ≠ {y}) : (A.representative v Z).toFun = fun _ => 0 :=
    (congrFun (rep_eq v) Z).trans (hoff _ hz)
  funext φ
  rw [siteBase,Fill.bare_single P.odd hx he,if_neg hn]

include F hX in
theorem contact_budget (hx : y ∈ X) (v : A.V y) (n : ℕ) :
    Budget A X (contact A g m n X v.val) (fillPrice P X * A.combined v) := by
  have H := F.critical
  obtain ⟨k,hk⟩ := H.represents n
  have hw := H.physical_good F.small.1.1 n hX
  have hk' : SupportedOnPolymers P.L 0 (fun X => k X) := by
    rw [hk]; exact stepInputK_supported _ (H.adm n).support
  have hu := H.unit_rates F.small.1.1 n
  rw [← hk] at hu
  have hε := A.S.small.range.1
  have := P.Ap
  have := P.Cp
  have ha := combined_nn v
  have hp := fill_pos P X
  have hf : globalCost P.L 0 0 A.S.rg.h (some P.κ) (fun X => A.representative v X) ≠ ⊤ := by
    rw [rep_eq]; exact (Anchored.spec v).field
  have ht : globalCost P.L 0 0 A.S.rg.t none (fun X => A.representative v X) ≠ ⊤ := by
    rw [rep_eq]; exact (Anchored.spec v).star
  have h₁ := Fill.join_bounds hw P.odd hk' (rep_support v) hX (rep_anchor v) A.radius_pos.le
    (.inl rfl) (q := some P.κ) (by simpa using P.κp.le) hf (by unfold unitField; positivity)
    (by linarith [F.units.1]) hu.1 (hX.2 y hx)
  have h₂ := Fill.join_bounds hw P.odd hk' (rep_support v) hX (rep_anchor v) (zero_le_one.trans A.ref_one)
    (.inr rfl) (q := none) (by simp) ht (by unfold unitStar; positivity)
    (by linarith [F.units.2]) hu.2 (hX.2 y hx)
  dsimp only at h₁ h₂
  rw [rep_eq] at h₁ h₂
  have h₃ := contact_support H hX F.small.1.1 n v
  rw [union_eq_left.mpr (singleton_subset_iff.mpr hx),contact_eq (K := k) hk] at h₃
  rw [contact_eq (K := k) hk]
  exact ⟨hX,h₃,mul_nonneg hp.le ha,mixed_transfer le_rfl h₂.1 h₁.1 hp.le⟩


open Wick
include F hX in
theorem strip_linear (hx : y ∈ X) {z : E3} (s : LinearSite A g m k y z) :
    Stripped A X (contact A g m k X s.mark.val) (siteBase A g m k X s.mark)
      (fillPrice P X * readPrice P .linear) := by
  apply strip_site (F := F) hX hx _ _ s.cap
  intro Z hz
  rw [s.value,wickData,Wick.off hz]

open Polymer Ins BMS.Spatial
lemma site_value (hx : y ∈ X) {z : E3} (s : LinearSite A g m k y z)
    (φ : BMS.Field A.S.rg.σ A.S.rg.hσ X) :
    siteBase A g m k X s.mark X φ = (evaluate ⟨y,hx⟩ z φ : ℂ) * baseUnit A g m k X X φ := by
  have he (Z) : (A.representative s.mark Z).toFun = A.wickData g m k y z .linear Z :=
    congrFun ((rep_eq s.mark).trans s.value) Z
  have hs (Z) (hz : Z ≠ {y}) : (A.representative s.mark Z).toFun = fun _ => 0 :=
    (he Z).trans (Wick.off hz)
  have hmul : X \ {y} = X.erase y := by ext; simp [and_comm]
  rw [baseUnit,BMS.Unit.pureWeight,if_pos rfl,siteBase,Fill.bare_single P.odd hx hs,
    if_pos rfl,hmul,← mul_prod_erase X (BMS.Unit.cell _ φ) hx,← mul_assoc]
  refine congrArg (· * _) ?_
  rw [readSub,dif_pos (singleton_subset_iff.mpr hx),he,wickData,at_anchor,Wick.mark,Wick.poly,
    evaluate,trace_restrictField _ _ _ _ s.inside,BMS.Unit.cell,dif_pos hx]
  rfl

lemma contact_affine (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (X : Finset Blk)
    (v w : Data A) (t : ℝ) :
    contact A g m k X (t • v + w) = t • contact A g m k X v + contact A g m k X w := by
  funext Y φ
  simp only [contact,mergeAt,Pi.add_apply,Pi.smul_apply,smul_sum,← sum_add_distrib]
  refine sum_congr rfl fun Z _ => ?_
  rw [← smul_mul_assoc]
  by_cases ha : Apart (Tch P.L) Z X
  · simp [ha]
  simp only [if_neg ha,BMS.Unit.eval]
  split <;> simp [add_mul]

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
