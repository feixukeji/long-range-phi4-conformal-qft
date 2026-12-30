import ConformalPhi4.UV.Prefix.Terminal
import ConformalPhi4.WardBoundedTranslation

/-! 短聚合物与绕环项用同一估计。在零场取前六项，
在整条线段上用 h 范数控制第六阶导数。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS JetN Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

private lemma sixth_order_at_one {F : ℝ → ℂ} {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hf : ContDiff ℝ 9 F)
    (h₀ : ∀ j ≤ 6, ‖iteratedDeriv j F 0‖ ≤ b)
    (h₆ : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖iteratedDeriv 6 F t‖ ≤ c) :
    ‖F 1‖ ≤ 6*b + c := by
  have aux (k : ℕ) : ∀ j, j+k = 6 → ∀ t ∈ Set.Icc (0:ℝ) 1,
      ‖iteratedDeriv j F t‖ ≤ k*b+c := by
    induction k with
    | zero =>
      intro j hj t ht
      simpa [show j = 6 by omega] using h₆ t ht
    | succ k ih =>
      intro j hj t ht
      have hd (s : ℝ) : HasDerivAt (iteratedDeriv j F) (iteratedDeriv (j+1) F s) s := by
        rw [iteratedDeriv_succ]
        exact (hf.differentiable_iteratedDeriv j (by exact_mod_cast (show j < 9 by omega)) s).hasDerivAt
      have h := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s _ => (hd s).hasDerivWithinAt) (ih (j+1) (by omega))
        (Set.left_mem_Icc.mpr zero_le_one) ht
      have h' : ‖t-0‖ ≤ 1 := by rw [sub_zero,Real.norm_of_nonneg ht.1]; exact ht.2
      have h'' := h.trans (mul_le_of_le_one_right (by positivity) h')
      push_cast
      linarith only [h'',norm_sub_norm_le (iteratedDeriv j F t) (iteratedDeriv j F 0),h₀ j (by omega)]
  simpa using aux 6 0 rfl 1 (Set.right_mem_Icc.mpr zero_le_one)

variable {a : ℕ} {X : Finset (Site a)} {ψ : Sm}

lemma dir_scale {B : ℝ} (hp : 0 < B) (hd : Direction B X ψ) {c : ℝ} (hc : 0 ≤ c) :
    Direction c X ((c/B) • ψ) := by
  refine ⟨fun x z => congrArg ((c/B) * ·) (hd.1 x z),fun i hi => ?_⟩
  rw [map_smul_eq_mul,Real.norm_of_nonneg (by positivity : 0 ≤ c/B)]
  exact (mul_le_mul_of_nonneg_left (hd.2 _ hi) (by positivity)).trans_eq (div_mul_cancel₀ _ hp.ne')

lemma reg_segment {κ : ℝ} (hk : 0 ≤ κ) (ψ : Sm) (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    reg κ X (u • ψ) ≤ reg κ X ψ := by
  refine prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun i _ => ?_
  let V := restrictSmooth 6 (by decide) {block 0 (rep i)}
  have h := reg_smul_le hk (V ψ) u hu
  rw [← map_smul] at h
  simpa only [V,largeReg_restrictSmooth,prod_singleton] using! h

private lemma along_scale (K : Sm → ℂ) {r : ℝ} (hr : 0 < r) (u : ℝ)
    {j : ℕ} (h : ContDiff ℝ j (along K 0 (r • ψ))) :
    ‖iteratedDeriv j (along K 0 ψ) u‖ =
      (r⁻¹)^j * ‖iteratedDeriv j (along K 0 (r • ψ)) (r⁻¹*u)‖ := by
  have he : (fun x => along K 0 (r • ψ) (r⁻¹*x)) = along K 0 ψ := by
    funext x
    rw [along,along,smul_smul,inv_mul_eq_div,div_mul_cancel₀ _ hr.ne']
  have hh := congrFun (iteratedDeriv_comp_const_smul h r⁻¹) u
  rw [he] at hh
  rw [hh,norm_smul,norm_pow,Real.norm_of_nonneg (inv_pos.mpr hr).le]

def jetFactor (B : ℝ) := B^6 * (Nat.factorial 6 : ℝ)

lemma jetFactor_pos {B : ℝ} (hb : 1 ≤ B) : 0 < jetFactor B := by
  have h := zero_lt_one.trans_le hb
  unfold jetFactor
  positivity

lemma shift_eval {h κ B b z C : ℝ} {K : Sm → ℂ}
    (hh : 1 ≤ h) (hk : 0 ≤ κ) (hb : 0 ≤ b) (hz : 0 ≤ z) (hC : 0 ≤ C)
    (hB : 1 ≤ B) (hd : Direction B X ψ) (hr : reg κ X ψ ≤ C)
    (hj : JetBd h κ X K b)
    (hstar : ∀ f, Direction 1 X f → Jn 9 (along K 0 f) 0 ≤ z) :
    ‖K ψ‖ ≤ 6 * (jetFactor B * z) + jetFactor B * C * h⁻¹^6 * b := by
  have hp := zero_lt_one.trans_le hB
  have hp' := zero_lt_one.trans_le hh
  have hu : ContDiff ℝ 9 (along K 0 ψ) := by
    have hd' := dir_scale hp hd hp'.le
    have hf := (hj 0 (periodic_zero _) _ hd').1
    have he : (fun x => along K 0 ((h/B) • ψ) ((h/B)⁻¹*x)) = along K 0 ψ := by
      funext x
      rw [along,along,smul_smul,inv_mul_eq_div,div_mul_cancel₀ _ (by positivity)]
    rw [← he]; exact hf.comp (contDiff_const.mul contDiff_id)
  have ha := jetFactor_pos hB
  have he : K ψ = along K 0 ψ 1 := by rw [along,one_smul,zero_add]
  rw [he]
  apply sixth_order_at_one (by positivity) (by positivity) hu
  · intro j hj'
    have hd' := dir_scale hp hd (show (0:ℝ) ≤ 1 by norm_num)
    have hu' : Direction h X ((1/B) • ψ) := ⟨hd'.1,fun i hi => (hd'.2 _ hi).trans hh⟩
    have hf := (hj 0 (periodic_zero _) _ hu').1
    rw [along_scale K (show 0 < 1/B by positivity) _
      (hf.of_le (by exact_mod_cast (show j ≤ 9 by omega))),mul_zero,one_div,inv_inv]
    rw [one_div] at hd' hu'
    refine (mul_le_mul (pow_le_pow_right₀ hB hj')
      ((norm_iter_le (show j ≤ 9 by omega) _ _).trans
        (mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le hj')) (hstar _ hd')
          (Jn_nonneg ..) (Nat.cast_nonneg _))) (norm_nonneg _) (by positivity)).trans_eq ?_
    unfold jetFactor; ring
  · intro u hu'
    have hd' := dir_scale hp hd hp'.le
    have hf := (hj 0 (periodic_zero _) _ hd').1
    have hm := hj.at_time (periodic_zero _) hd' ((h/B)⁻¹*u)
    rw [zero_add,smul_smul,inv_mul_eq_div,div_mul_cancel₀ _ (by positivity)] at hm
    rw [div_eq_inv_mul u,inv_div] at hm
    rw [along_scale K (show 0 < h/B by positivity) _
      (hf.of_le (by norm_num : (6:WithTop ℕ∞) ≤ 9)),inv_div,div_pow]
    have ht := (norm_iter_le (show 6 ≤ 9 by decide) _ _).trans (mul_le_mul_of_nonneg_left
      (hm.trans (mul_le_mul_of_nonneg_left ((reg_segment hk ψ u hu').trans hr) hb))
      (Nat.cast_nonneg _))
    refine (mul_le_mul_of_nonneg_left ht (show 0 ≤ B^6 / h^6 by positivity)).trans_eq ?_
    unfold jetFactor; ring

end
end ConformalPhi4.Volume
