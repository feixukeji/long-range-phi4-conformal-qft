import ConformalPhi4.WardBulkSpan

/-! The term produced by the initial displacement at fixed depth.
The mixed input need not have a spare exponential in its cardinality. -/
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
variable {F} (G : Context F U) {j : E3 → ℝ} {X : Finset Blk} (hx : y ∈ X)
  (hj : Located X j) (ht : mass j ≤ T)
  {w : Family A} {a t δ : ℝ} (hw : Volume.Input A (2*P.κ) X w)
  (hr : RealData (values w)) (ha : 0 ≤ a)
  (hb : Volume.large A 0 0 (2*P.κ) (values w) ≤ ENNReal.ofReal a)
  (v : A.RealV) (hv : Anchored.size v.val ≤ t)
  (hd : δ = 0 ∨ BlockGap (cover P.L X) (cover P.L {Δ₀}) δ)

variable {q : ℝ} (hf : TestAt x R M f) (hr' : R+2 ≤ (r:ℝ)) (hm : mass (f ∘ euclid) ≤ T)
open MobileSource

include F in
lemma contact_zero_weight (n : ℕ) (hX : IsPoly P.L 0 X) (v : A.RealV) :
    Volume.large A 0 0 P.κ (contact A g m n X v.val.val) ≤
      ENNReal.ofReal (fillPrice P X * Anchored.size v.val) := by
  obtain ⟨k,hk⟩ := F.critical.represents n
  have hs : SupportedOnPolymers P.L 0 (fun Y => k Y) := by
    rw [hk]; exact stepInputK_supported _ (F.critical.adm n).support
  have h := (F.critical.unit_rates F.small.1.1 n).1
  rw [← hk] at h
  have hk₁ := h.trans (ENNReal.ofReal_le_ofReal (by linarith [F.units.1] : unitField P ε ≤ 1))
  have hf : globalCost P.L 0 0 A.S.rg.h (some P.κ) (fun X => A.representative v.val X) ≠ ⊤ := by
    rw [rep_eq]; exact (Anchored.spec v.val).field
  have hb := (Fill.join_bounds (F.critical.physical_good F.small.1.1 n hX) P.odd hs
    (rep_support v.val) hX (rep_anchor v.val) A.radius_pos.le (.inl rfl)
    (q := some P.κ) (by simpa using P.κp.le) hf zero_lt_one le_rfl hk₁ rfl).1
  rw [rep_eq] at hb
  rw [contact_eq (K := k) hk,ENNReal.ofReal_mul (fill_pos P X).le,Anchored.size_eq]
  exact hb

include F hf hr' in
theorem fixed_shift (n : ℕ) (v : A.RealV) :
    let z := mobileInitial A g m n r x f v
    let b := startPrice D P M r * Anchored.size v.val
    RealData z ∧ AtMark A 0 (boxAt x r ∪ {Δ₀}) z ∧
      Volume.large A 0 0 (2*P.κ) z ≤ ENNReal.ofReal b ∧
      ∃ u : Family A, values u = z ∧ Volume.Input A (2*P.κ) (boxAt x r) u ∧
        AtMark A 0 {Δ₀} (values u) := by
  intro z b
  have hε := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have h₀ := F.small.2.trans (pow_le_one₀ A.S.small.range.1.le hε)
  have hb := boxAt_poly P.odd.pos x r
  have h := contact_support F.critical hb F.small.1.1 n v.val
  have hw : AtMark A 0 (boxAt x r ∪ {Δ₀}) z := shift_support h _
  have hd : Volume.large A 0 0 (2*P.κ) z ≤ ENNReal.ofReal b := by
    refine (move_large 0 h (fun _ hY => TestAt.regulator A n hf hr' hY)).trans
      ((mul_le_mul_of_nonneg_left (contact_zero_weight (F := F) n hb v) zero_le).trans ?_)
    have hp : 0 < shiftCost D P.κ M r := Real.exp_pos _
    rw [← ENNReal.ofReal_mul hp.le]
    unfold b startPrice
    rw [← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (fill_box P x r) hp.le) (apply_nonneg _ _))
  have h₁ : AtMark A 0 (boxAt x r) z :=
    ⟨hw.1,fun X hx => hw.2.1 X (fun h => hx (subset_union_left.trans h)),hw.2.2⟩
  obtain ⟨u,hu,hi⟩ := realize h₀ hb h₁ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hd)
  refine ⟨fun X φ => contact_real (B₀ := boxAt x r) F.critical n (w := v.val.val) v.property X _,
    hw,hd,u,hu,hi,?_⟩
  rw [hu]
  exact ⟨hw.1,fun X hx => hw.2.1 X (fun h => hx (subset_union_right.trans h)),hw.2.2⟩

def shiftRate (U : PairPlan P) (C T : ℝ) : ℕ → ℝ
  | 0 => 4
  | l+1 => fixedRate U C T ^ l * stepPrice U T

lemma shiftRate_pos (U : PairPlan P) (hC : 0 < C) (T : ℝ) (l : ℕ) :
    0 < shiftRate U C T l := by
  cases l
  · norm_num [shiftRate]
  exact mul_pos (pow_pos (fixedRate_pos U hC T) _) (step_pos U _)

include G hf hr' hm in
theorem Context.fixed_contact (n l : ℕ) (v : A.RealV) :
    |finalValue A g m n l (f ∘ euclid) (mobileInitial A g m n r x f v)| ≤
      shiftRate U C T l * fixedReach P r x l * (startPrice D P M r * Anchored.size v.val) := by
  obtain ⟨hz,hw,hd,u,hu,hi,hc⟩ := fixed_shift (F := F) hf hr' n v
  have hb := mul_nonneg (start_pos D P M r).le (apply_nonneg Anchored.size v.val)
  cases l with
  | zero =>
    have h := G.span_terminal (base_mem x r) hb n hw hz
      ((star_control F _).trans hd) (mobile_distance P x r 0)
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (fixedReach_le P r x 0 0 (by norm_num)) (by norm_num : (0:ℝ) ≤ 4)) hb)
  | succ l =>
    rw [← hu] at hz hd ⊢
    have hj := (hf.encloses hr').located hf.bounded.compact
    obtain ⟨w,he,h⟩ := G.span_step hj hm hi hz hb hd (MobileSetup.distance P x r 0).2 n hc
    rw [finalValue_step,← he]
    have h₁ := G.value_bound (next_bound A hm) (nextSource_BC (zero_lt_one.trans P.L1) _ hj.1) (n+1) l w
    have h₂ := (fixedRate_pos U G.cp T).le
    have h₃ := mul_nonneg (step_pos U T).le hb
    refine (h₁.trans (mul_le_mul_of_nonneg_left
      (h.trans (mul_le_mul_of_nonneg_right (fixedReach_le P r x (l+1) 1 (by omega)) h₃))
      (pow_nonneg h₂ _))).trans_eq ?_
    rw [shiftRate]; ring

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
