import ConformalPhi4.BMS.PolymerWeight
import ConformalPhi4.WardJointGlobal

/-! B9 的数值求和：对任意实权指数，用同一有限区域控制输出根的
每个有限部分和，再取上确界。 -/
open Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Order.Fluct
open Flow Flow.FC Tiling Classical Polymer Reblock Extraction Cluster ActBound Step Joint
noncomputable section
set_option maxHeartbeats 800000
attribute [local irreducible] Dg

def mult (p : ℝ) := (2:ℝ)^|p| * 2
def buffer (p : ℝ) := mult p * Real.exp 1 * 2
def unitWeight (L : ℕ) (p : ℝ) (_ : Blk) := mult p * (L:ℝ)^5
def fee (L : ℕ) (p : ℝ) := (Dg L:ℝ) * (buffer p ^ 8 * (L:ℝ)^5)

variable {L : ℕ} {p : ℝ} {X Z A : Finset Blk}

lemma mult_one (p : ℝ) : 1 ≤ mult p :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_rpow one_le_two (abs_nonneg _)) one_le_two

lemma buffer_one (p : ℝ) : 1 ≤ buffer p :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (mult_one p)
    (Real.one_le_exp zero_le_one)) one_le_two

lemma fee_pos (ho : Odd L) (p : ℝ) : 0 < fee L p := by
  have hD := zero_lt_one.trans_le (one_le_Dg (L := L))
  have hl := ho.pos
  have hb := zero_lt_one.trans_le (buffer_one p)
  unfold fee
  positivity

lemma weight_le (L : ℕ) (p : ℝ) (Z : Finset Blk) :
    polymerWeight L p Z * ENNReal.ofReal ((2:ℝ)^Z.card) ≤
      ENNReal.ofReal (gw (unitWeight L p) Z) := by
  unfold unitWeight
  rw [polymerWeight,← ENNReal.ofReal_mul (by positivity),gw_const
    (c := mult p * (L:ℝ)^5) (fun _ _ => rfl)]
  apply ENNReal.ofReal_le_ofReal
  rw [mult,mul_pow,mul_pow,← pow_mul,Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (by positivity) (Real.rpow_le_rpow_of_exponent_le one_le_two (le_abs_self _)) _) (by positivity))
      (by positivity)

variable (ho : Odd L) (hl : 180 ≤ L) (hp : buffer p ^ 9 ≤ (L:ℝ))
include ho hl hp

private lemma power (hx : IsPoly L 0 X) :
    gw (γe ∅ (unitWeight L p) 1) (X.image (up (L := L))) * 2^X.card ≤
      buffer p ^ 8 * ((L:ℝ)^5)^X.card := by
  let r := (X.image (up (L := L))).card
  have hr : r ≤ X.card := card_image_le
  have hL : (1:ℝ) ≤ L := by exact_mod_cast ho.pos
  have hb := zero_lt_one.trans_le (buffer_one p)
  have hm := one_le_mul_of_one_le_of_one_le (mult_one p) (Real.one_le_exp zero_le_one)
  have he : gw (γe ∅ (unitWeight L p) 1) (X.image (up (L := L))) =
      (mult p * Real.exp 1 * (L:ℝ)^5)^r := by
    refine gw_const fun x _ => ?_
    simp only [γe,notMem_empty,if_false,unitWeight]; ring
  rw [he,mul_pow,mul_right_comm,← pow_mul,← pow_mul]
  refine le_trans (b := buffer p ^ X.card * (L:ℝ)^(5*r)) ?_ ?_
  · rw [buffer,mul_pow _ (2:ℝ)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hm hr) (by positivity)) (by positivity)
  · by_cases hn : X.card ≤ 8
    · exact mul_le_mul (pow_le_pow_right₀ (buffer_one p) hn)
        (pow_le_pow_right₀ hL (by omega)) (by positivity) (by positivity)
    have hlarge : 9*r ≤ 8*X.card := clos_up ho hl hx.2 hx.1 (by omega)
    have hpow : buffer p ^ X.card ≤ (L:ℝ)^(X.card-r) := by
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hp _)
      rw [← pow_mul]
      exact pow_le_pow_right₀ (buffer_one p) (by omega)
    refine (mul_le_mul_of_nonneg_right hpow (by positivity)).trans ?_
    rw [← pow_add]
    exact (pow_le_pow_right₀ hL (show X.card-r+5*r ≤ 5*X.card by omega)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (buffer_one _)))

variable {k : Finset Blk → ℝ} {d β : ℝ}

private lemma roots (hA : ∀ x ∈ A, x.lev = 1) (hk : ∀ X, 0 ≤ k X)
    (hs : ∀ X, ¬ IsPoly L 0 X → k X = 0) (hd : 0 ≤ d) (hb : 0 ≤ β)
    (hn : ∀ y, ∑ X ∈ (kids L A).powerset.filter (fun X => y ∈ X), ((L:ℝ)^5)^X.card*k X ≤ β)
    (x : Blk) :
    ∑ a ∈ (labels L A).filter (fun a => x ∈ cl (up (L := L)) a),
      gw (γe ∅ (unitWeight L p) 1) (cl (up (L := L)) a) * weight k d a ≤ fee L p * (β+d) := by
  let q := up (L := L)
  have hD := zero_lt_one.trans_le (one_le_Dg (L := L))
  have hL : (1:ℝ) ≤ L := by exact_mod_cast ho.pos
  have hu := zero_lt_one.trans_le (buffer_one p)
  have hf : (((kids L A).filter fun l => q l = x).card:ℝ) ≤ Dg L := by
    by_cases hx : x ∈ A
    · exact (geomB ho hl (i := 0) hA).fib _ (by rw [image_kids ho (i := 0) hA]; exact hx)
    · rw [filter_false_of_mem]
      · rw [card_empty,Nat.cast_zero]; exact hD.le
      · intro l h he
        exact hx (he ▸ (mem_kids ho (i := 0) hA).mp h)
  unfold labels
  rw [sum_disjSum_filter,mul_add (fee L p)]
  refine add_le_add ?_ ?_
  · let f (X : Finset Blk) := buffer p ^ 8 * (((L:ℝ)^5)^X.card*k X)
    have hn₀ (X) : 0 ≤ f X := by have := hk X; unfold f; positivity
    refine le_trans (b := ∑ X ∈ (polys (kids L A)).filter (fun X => x ∈ X.image q), f X)
      (sum_le_sum fun X _ => ?_) ((Tiling.sum_image_le _ q hn₀ x).trans ?_)
    · change gw _ (X.image (up (L := L))) * (2^X.card*k X) ≤ buffer p ^ 8 * (((L:ℝ)^5)^X.card*k X)
      by_cases hx : IsPoly L 0 X
      · rw [← mul_assoc,← mul_assoc]; exact mul_le_mul_of_nonneg_right (power ho hl hp hx) (hk _)
      · simp [hs X hx]
    · refine le_trans (b := ∑ _y ∈ (kids L A).filter (fun l => q l = x), buffer p ^ 8 * β)
        (sum_le_sum fun y _ => ?_) ?_
      · unfold f
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hn y) (by positivity)
      · rw [sum_const,nsmul_eq_mul,fee,mul_assoc (Dg L:ℝ)]
        exact mul_le_mul hf (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
          (by positivity) (one_le_pow₀ hL)) hb) (by positivity) hD.le
  · simp only [cl,Sum.elim_inr,mem_singleton,weight,site,card_singleton,pow_one,gw,prod_singleton,
      γe,notMem_empty,if_false,unitWeight,@eq_comm Blk x]
    rw [sum_const,nsmul_eq_mul,fee,mul_assoc (Dg L:ℝ)]
    have hm := zero_lt_one.trans_le (mult_one p)
    refine mul_le_mul hf ?_ (by positivity) hD.le
    exact (show mult p*(L:ℝ)^5*Real.exp 1*(2*d) = (buffer p * (L:ℝ)^5)*d by unfold buffer; ring).trans_le
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_self_pow₀ (buffer_one p) (by decide : 8 ≠ 0)) (by positivity)) hd)

private lemma finite_sum (hA : ∀ x ∈ A, x.lev = 1) (hk : ∀ X, 0 ≤ k X)
    (hs : ∀ X, ¬ IsPoly L 0 X → k X = 0) (hd : 0 ≤ d) (hb : 0 ≤ β)
    (hn : ∀ y, ∑ X ∈ (kids L A).powerset.filter (fun X => y ∈ X), ((L:ℝ)^5)^X.card*k X ≤ β)
    (hsmall : Dg L * (fee L p * (β+d)) ≤ 1) (x : Blk) :
    ∑ Z ∈ A.powerset.filter (fun Z => x ∈ Z), gw (unitWeight L p) Z * majorant L A k d Z ≤
      fee L p * (β+d) := by
  let q := up (L := L)
  have hG := geomB ho hl (i := 0) hA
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
  have hg (x) : 1 ≤ unitWeight L p x :=
    one_le_mul_of_one_le_of_one_le (mult_one p) (one_le_pow₀ (by exact_mod_cast ho.pos))
  have h := stage hG hh hv hg (cost_real hk hd) (le_refl (0:ℝ)) (zero_add 1)
    (mul_nonneg (fee_pos ho p).le (add_nonneg hb hd)) hsmall (R := fun _ => fee L p * (β+d))
    (roots ho hl hp hA hk hs hd hb hn) (fun _ _ => le_rfl) x
  have he : γe ∅ (unitWeight L p) 0 = unitWeight L p := by ext l; simp [γe]
  rw [h₁,he] at h
  exact h

theorem global_sum {N f : Finset Blk → ℝ≥0∞} {a : ℝ≥0∞} (hd : 0 ≤ d) (hb : 0 ≤ β)
    (hs : ∀ X, ¬ IsPoly L 0 X → N X = 0)
    (hn : polymerNorm L 0 0 N ≤ ENNReal.ofReal β)
    (hsmall : Dg L * (fee L p * (β+d)) ≤ 1)
    (hf : ∀ Z, IsPoly L 1 Z → f Z ≤
      a * ENNReal.ofReal ((2:ℝ)^Z.card * majorant L (nb Z) (fun X => (N X).toReal) d Z)) :
    polymerNorm L 1 p f ≤ a * ENNReal.ofReal (fee L p * (β+d)) := by
  let k (X) := (N X).toReal
  have hk (X) : 0 ≤ k X := ENNReal.toReal_nonneg
  have hk' (X) (hx : ¬ IsPoly L 0 X) : k X = 0 := by simp [k,hs X hx]
  have hm := majorant_pos (L := L) hk hd
  have hg (Z) : 0 ≤ gw (unitWeight L p) Z :=
    prod_nonneg fun _ _ => mul_nonneg (zero_le_one.trans (mult_one _)) (by positivity)
  refine iSup_le fun x => ?_
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  let A := S.biUnion (fun Z => nb Z.val)
  have hA (l) (h : l ∈ A) : l.lev = 1 := by
    obtain ⟨Z,_,hl⟩ := mem_biUnion.mp h
    exact nb_lev Z.property.1.2 _ hl
  have hsub (Z) (hZ : Z ∈ S) : nb Z.val ⊆ A := fun _ h => mem_biUnion.mpr ⟨_,hZ,h⟩
  have h := finite_sum ho hl hp hA hk hk' hd hb (Joint.pinned ho hb hs hn hA) hsmall x.val
  have h₁ : S.image Subtype.val ⊆ A.powerset.filter (fun Z => x.val ∈ Z) := by
    intro Z hZ
    obtain ⟨W,hW,rfl⟩ := mem_image.mp hZ
    exact mem_filter.mpr ⟨mem_powerset.mpr ((self_nb _).trans (hsub W hW)),W.property.2⟩
  have ht := ENNReal.ofReal_le_ofReal ((sum_le_sum_of_subset_of_nonneg h₁
    (fun Z _ _ => mul_nonneg (hg Z) (hm A Z))).trans h)
  rw [ENNReal.ofReal_sum_of_nonneg (fun Z _ => mul_nonneg (hg Z) (hm A Z)),
    sum_image (fun _ _ _ _ h => Subtype.ext h)] at ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht zero_le)
  rw [mul_sum]
  refine sum_le_sum fun Z hZ => ?_
  refine (mul_le_mul_of_nonneg_left (hf Z.val Z.property.1) zero_le).trans ?_
  rw [mul_left_comm,ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ)^Z.val.card),
    ← mul_assoc (polymerWeight ..),ENNReal.ofReal_mul (hg _)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (weight_le ..) (ENNReal.ofReal_le_ofReal
    (majorant_mono ho hA Z.property.1 (hsub Z hZ) hk hd)) zero_le zero_le) zero_le

end
end ConformalPhi4.BMS.Order.Fluct
