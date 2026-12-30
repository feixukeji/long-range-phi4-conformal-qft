import ConformalPhi4.WardJointTerm
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Rooted estimates for the numerical majorant. The weight includes
the uncovered potential and the p+4 buffer for extraction. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 650000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {y : Blk} {X Y Z : Finset Blk} {p : ℝ}
open Polymer Reblock Extraction Cluster ActBound Step
namespace Joint
attribute [local irreducible] Dg

def base (L : ℕ) (_ : Blk) := 2^15 * (L:ℝ)^5

def price (L : ℕ) := (Dg L : ℝ) * (2^144 * (L:ℝ)^5)

lemma price_pos (ho : Odd L) : 0 < price L := by
  have hD := zero_lt_one.trans_le (one_le_Dg (L := L))
  have hl := ho.pos
  unfold price; positivity

lemma ge180 (hl : (4096:ℝ)^9 ≤ L) : 180 ≤ L := by
  exact_mod_cast (by linarith : (180:ℝ) ≤ L)

variable (ho : Odd L) (hl : (4096:ℝ)^9 ≤ L)
include ho hl

lemma root_power (hx : IsPoly L 0 X) :
    gw (γe ∅ (base L) 1) (X.image (up (L := L))) * 2^X.card ≤
      2^144 * ((L:ℝ)^5)^X.card := by
  let n := X.card
  let m := (X.image (up (L := L))).card
  have hm : m ≤ n := card_image_le
  have hL : (1:ℝ) ≤ L := by exact_mod_cast ho.pos
  have he : Real.exp 1 ≤ 4 := Real.exp_one_lt_three.le.trans (by norm_num)
  have h₀ : 0 < (L:ℝ) := zero_lt_one.trans_le hL
  have hW : gw (γe ∅ (base L) 1) (X.image (up (L := L))) =
      (2^15 * Real.exp 1 * (L:ℝ)^5)^m := by
    refine gw_const fun l _ => ?_
    simp only [γe,notMem_empty,if_false,base]; ring
  rw [hW,mul_pow,mul_right_comm]
  have h₁ : (2^15 * Real.exp 1)^m * 2^n ≤ (2:ℝ)^(18*n) := by
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 2^15)) m)
      (by positivity : (0:ℝ) ≤ 2^n)).trans ?_
    rw [show (2:ℝ)^15 * 4 = 2^17 by norm_num,← pow_mul,← pow_add]
    exact pow_le_pow_right₀ one_le_two (by omega)
  refine (mul_le_mul_of_nonneg_right h₁ (by positivity : (0:ℝ) ≤ ((L:ℝ)^5)^m)).trans ?_
  by_cases hn : n ≤ 8
  · exact mul_le_mul (pow_le_pow_right₀ one_le_two (by omega))
      (pow_le_pow_right₀ (one_le_pow₀ hL) hm) (by positivity) (by positivity)
  have hh : 9*m ≤ 8*n := clos_up ho (ge180 hl) hx.2 hx.1 (show 9 ≤ n by omega)
  have hu : 2^(18*n) ≤ (L:ℝ)^(5*(n-m)) := by
    have hp : (2:ℝ)^108 ≤ L := by rw [show (2:ℝ)^108 = 4096^9 by norm_num]; exact hl
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hp (5*(n-m)))
    rw [← pow_mul]
    exact pow_le_pow_right₀ one_le_two (by omega)
  rw [← pow_mul (L:ℝ),← pow_mul (L:ℝ)]
  refine (mul_le_mul_of_nonneg_right hu (by positivity : (0:ℝ) ≤ (L:ℝ)^(5*m))).trans ?_
  rw [← pow_add,show 5*(n-m) + 5*m = 5*X.card from by change _ = 5*n; omega]
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)

variable {A : Finset Blk} {k : Finset Blk → ℝ} {d β : ℝ}

theorem roots (hA : ∀ x ∈ A, x.lev = 1) (hk : ∀ X, 0 ≤ k X)
    (hs : ∀ X, ¬ IsPoly L 0 X → k X = 0) (hd : 0 ≤ d) (hb : 0 ≤ β)
    (hn : ∀ y, ∑ X ∈ (kids L A).powerset.filter (fun X => y ∈ X), ((L:ℝ)^5)^X.card*k X ≤ β)
    (x : Blk) :
    ∑ a ∈ (labels L A).filter (fun a => x ∈ cl (up (L := L)) a),
      gw (γe ∅ (base L) 1) (cl (up (L := L)) a) * weight k d a ≤ price L * (β+d) := by
  let q := up (L := L)
  have hD := zero_lt_one.trans_le (one_le_Dg (L := L))
  have hL : (1:ℝ) ≤ L := by exact_mod_cast ho.pos
  have hf : (((kids L A).filter fun l => q l = x).card:ℝ) ≤ Dg L := by
    by_cases hx : x ∈ A
    · exact (geomB ho (ge180 hl) (i := 0) hA).fib _ (by rw [image_kids ho (i := 0) hA]; exact hx)
    · rw [filter_false_of_mem]
      · rw [card_empty,Nat.cast_zero]; exact hD.le
      · intro l hl he
        exact hx (he ▸ (mem_kids ho (i := 0) hA).mp hl)
  unfold labels
  rw [sum_disjSum_filter,mul_add (price L)]
  refine add_le_add ?_ ?_
  · let f (X : Finset Blk) := (2:ℝ)^144 * (((L:ℝ)^5)^X.card*k X)
    have hn₀ (X) : 0 ≤ f X := by have := hk X; unfold f; positivity
    refine le_trans (b := ∑ X ∈ (polys (kids L A)).filter (fun X => x ∈ X.image q), f X)
      (sum_le_sum fun X _ => ?_) ((Tiling.sum_image_le _ q hn₀ x).trans ?_)
    · change gw _ (X.image (up (L := L))) * (2^X.card*k X) ≤ 2^144 * (((L:ℝ)^5)^X.card*k X)
      by_cases hx : IsPoly L 0 X
      · rw [← mul_assoc,← mul_assoc]; exact mul_le_mul_of_nonneg_right (root_power ho hl hx) (hk _)
      · simp [hs X hx]
    · refine le_trans (b := ∑ _y ∈ (kids L A).filter (fun l => q l = x), (2:ℝ)^144 * β)
        (sum_le_sum fun y _ => ?_) ?_
      · unfold f
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hn y) (by positivity)
      · rw [sum_const,nsmul_eq_mul,price,mul_assoc (Dg L:ℝ)]
        refine mul_le_mul hf ?_ (by positivity) hD.le
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
          (one_le_pow₀ hL)) hb
  · simp only [cl,Sum.elim_inr,mem_singleton,weight,site,card_singleton,pow_one,gw,prod_singleton,
      γe,notMem_empty,if_false,base]
    simp only [@eq_comm Blk x]
    rw [
      sum_const,nsmul_eq_mul,price,mul_assoc (Dg L:ℝ)]
    refine mul_le_mul hf ?_ (by positivity) hD.le
    have ht : (2:ℝ)^15 * Real.exp 1 * 2 ≤ 2^144 := by linarith [Real.exp_one_lt_three]
    exact (show 2^15*(L:ℝ)^5*Real.exp 1*(2*d) =
        (2^15*Real.exp 1*2*(L:ℝ)^5)*d by ring).trans_le
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (by positivity)) hd)


lemma majorant_sum (hA : ∀ x ∈ A, x.lev = 1) (hk : ∀ X, 0 ≤ k X)
    (hs : ∀ X, ¬ IsPoly L 0 X → k X = 0) (hd : 0 ≤ d) (hb : 0 ≤ β)
    (hn : ∀ y, ∑ X ∈ (kids L A).powerset.filter (fun X => y ∈ X), ((L:ℝ)^5)^X.card*k X ≤ β)
    (hsmall : Dg L * (price L * (β+d)) ≤ 1) (x : Blk) :
    ∑ Z ∈ A.powerset.filter (fun Z => x ∈ Z), gw (base L) Z * majorant L A k d Z ≤
      price L * (β+d) := by
  let q := up (L := L)
  have hG := geomB ho (ge180 hl) (i := 0) hA
  have h₁ : (kids L A).image q = A := image_kids ho (i := 0) hA
  have hh (i) (hi : i ∈ labels L A) : cl q i ⊆ (kids L A).image q := by
    cases i with
    | inl X => exact image_subset_image (mem_polys.mp (inl_mem_disjSum.mp hi)).1
    | inr l => exact singleton_subset_iff.mpr (mem_image_of_mem _ (inr_mem_disjSum.mp hi))
  have hv (S) (_ : S ⊆ labels L A) (_ : Ok (Tch L) S) (a) (_ : a ∈ S) (b) (_ : b ∈ S)
      (hne : a ≠ b) (h : tch (Tch L) (cl q) a b) : link (Tch L) ∅ (cl q) a b := by
    have ha := h.resolve_left hne
    unfold Apart at ha
    push Not at ha
    simpa only [link,sdiff_empty] using ha
  have hg (x) : 1 ≤ base L x :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ (by exact_mod_cast ho.pos))
  have hu := price_pos ho
  have h := stage hG hh hv hg (cost_real hk hd) (le_refl (0:ℝ)) (zero_add 1)
    (mul_nonneg hu.le (add_nonneg hb hd)) hsmall (R := fun _ => price L * (β+d))
    (roots ho hl hA hk hs hd hb hn) (fun _ _ => le_rfl) x
  have he : γe ∅ (base L) 0 = base L := by ext l; simp [γe]
  rw [h₁,he] at h
  exact h

omit ho hl in
lemma majorant_pos (hk : ∀ X, 0 ≤ k X) (hd : 0 ≤ d) (A Z : Finset Blk) :
    0 ≤ majorant L A k d Z := nact_nonneg (cost_real hk hd) Z

omit hl in
lemma majorant_mono (hA : ∀ x ∈ A, x.lev = 1) (hz : IsPoly L 1 Z)
    (h : nb Z ⊆ A) (hk : ∀ X, 0 ≤ k X) (hd : 0 ≤ d) :
    majorant L (nb Z) k d Z ≤ majorant L A k d Z := by
  have hs : kids L (nb Z) ⊆ kids L A := fun _ hx =>
    (mem_kids ho (i := 0) hA).mpr (h ((mem_kids ho (i := 0) (nb_lev hz.2)).mp hx))
  have hu : labels L (nb Z) ⊆ labels L A := by
    rintro (X|x) hx
    · obtain ⟨h₁,h₂⟩ := mem_polys.mp (inl_mem_disjSum.mp hx)
      exact inl_mem_disjSum.mpr (mem_polys.mpr ⟨h₁.trans hs,h₂⟩)
    · exact inr_mem_disjSum.mpr (hs (inr_mem_disjSum.mp hx))
  unfold majorant nact Extraction.act
  refine sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter _ (filter_subset_filter _ (powerset_mono.mpr hu))) ?_
  intro S _ _
  split
  · exact prod_nonneg fun _ _ => cost_real hk hd _
  · exact le_rfl

end Joint
end
end ConformalPhi4.BMS
