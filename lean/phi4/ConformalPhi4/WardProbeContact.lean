import ConformalPhi4.WardProbeUnit
import ConformalPhi4.WardBareJoin
import ConformalPhi4.WardBareCost

/-! Absolute bounds for the two pieces of a collected Wick insertion. -/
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

lemma mark_sub (hu : AtMark A 0 X u) (hv : AtMark A 0 X v) :
    AtMark A 0 X (u-v) :=
  ⟨fun Y hn φ => by simp only [Pi.sub_apply,hu.1 Y hn,hv.1 Y hn,sub_zero],
    fun Y hn φ => by simp only [Pi.sub_apply,hu.2.1 Y hn,hv.2.1 Y hn,sub_zero],
    fun Y => (hu.2.2 Y).sub (hv.2.2 Y)⟩

lemma mixed_transfer {v : A.V y} (h₀ : A.combined v ≤ a)
    (hs : Volume.star A 0 0 u ≤ ENNReal.ofReal d * Volume.star A 0 0 v.val)
    (hl : Volume.large A 0 0 P.κ u ≤ ENNReal.ofReal d * Volume.large A 0 0 P.κ v.val)
    (hd : 0 ≤ d) : mixed A 0 P.κ u ≤ ENNReal.ofReal (d*a) := by
  have h := ENNReal.ofReal_le_ofReal h₀
  rw [combined_eq] at h
  rw [ENNReal.ofReal_mul hd]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h zero_le)
  refine max_le (hs.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le)) ?_
  refine (mul_le_mul_of_nonneg_left hl zero_le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le

def baseContact (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (X : Finset Blk) (v : A.V Δ₀) :=
  Fill.bare P.L (A.physicalWeight g m n) (A.representative v) X

include F hX in
theorem strip_contact (hx : Δ₀ ∈ X) (v : A.V Δ₀)
    (hoff : ∀ Z, Z ≠ {Δ₀} → v.val Z = fun _ => 0) (hb : A.combined v ≤ a) (n : ℕ) :
    Stripped A X (contact A g m n X v.val) (baseContact A g m n X v) (fillPrice P X * a) := by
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
    (by linarith [F.units.1]) hu.1 rfl
  have h₂ := Fill.join_bounds hw P.odd hk' (rep_support v) hX (rep_anchor v) (zero_le_one.trans A.ref_one)
    (.inr rfl) (q := none) (by simp) ht (by unfold unitStar; positivity)
    (by linarith [F.units.2]) hu.2 rfl
  dsimp only at h₁ h₂
  rw [rep_eq] at h₁ h₂
  have h₃ := contact_support H hX F.small.1.1 n v
  rw [union_eq_left.mpr (singleton_subset_iff.mpr hx),contact_eq (K := k) hk] at h₃
  have h₄ : AtMark A 0 X (baseContact A g m n X v) := Fill.bare_support hw (rep_support v) hX (rep_anchor v)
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
  have he (Z) (hz : Z ≠ {Δ₀}) : (A.representative v Z).toFun = fun _ => 0 :=
    (congrFun (rep_eq v) Z).trans (hoff _ hz)
  funext φ
  rw [baseContact,Fill.bare_single P.odd hx he,if_neg hn]

include F hX in
theorem strip_wick (hx : Δ₀ ∈ X) (j : Wick.Power) (n : ℕ) :
    Stripped A X (contact A g m n X (F.vectorAt n j).val)
      (baseContact A g m n X (F.vectorAt n j)) (fillPrice P X * readPrice P j) := by
  apply strip_contact (F := F) hX hx _ _ (F.vector_cost n j)
  intro Z hz
  rw [vectorAt,(F.vector n j).eq,wickData,Wick.off hz]

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
