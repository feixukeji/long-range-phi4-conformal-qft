import ConformalQFT.MeshPairs

/-! An integrable majorant for all three pair kernels after the two
Wick differences have been divided by the squared cut radius. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling
noncomputable section
set_option maxHeartbeats 1100000

def pairMajorant (H : ℕ) (z : Site) :=
  if ‖point H z‖ < 1 then radius H z ^ (-(11/4):ℝ) else 0

lemma majorant_nonneg {H : ℕ} (hH : Odd H) (z : Site) : 0 ≤ pairMajorant H z := by
  unfold pairMajorant
  split
  · exact Real.rpow_nonneg (radius_pos hH z).le _
  · exact le_rfl

lemma majorant_row : ∃ C > (0:ℝ), ∀ H : ℕ, Odd H → ∀ E : Finset Site, ∀ x : Site,
    (∑ y ∈ E, pairMajorant H (x-y)) ≤ C * (H:ℝ)^3 := by
  obtain ⟨C,hC,h⟩ := dyadic_bound (by norm_num : (11/4:ℝ) ∈ Ioo 0 3)
  refine ⟨C,hC,fun H hH E x => ?_⟩
  have hh : 1 ≤ (H:ℝ) := by exact_mod_cast hH.pos
  have hp := zero_lt_one.trans_le hh
  let S := E.image (fun y => x-y)
  let D := S.filter fun z => ‖point H z‖ < 1
  have he : (∑ y ∈ E, pairMajorant H (x-y)) = ∑ z ∈ D, radius H z ^ (-(11/4):ℝ) := by
    rw [show (∑ y ∈ E, pairMajorant H (x-y)) = ∑ z ∈ S, pairMajorant H z from
      (Finset.sum_image (s := E) (f := pairMajorant H) (g := fun y => x-y)
        (fun _ _ _ _ he => sub_right_inj.mp he)).symm]
    simp only [pairMajorant,D,Finset.sum_filter]
  rw [he,← div_le_iff₀ (pow_pos hp 3),div_eq_inv_mul,← inv_pow]
  simpa only [Real.one_rpow,mul_one] using! h _ (inv_pos.mpr hp) 1
    (inv_le_one_of_one_le₀ hh) D (fun _ hz => (Finset.mem_filter.mp hz).2.le)

theorem majorant_pairs :
    ∃ C > (0:ℝ), ∀ H : ℕ, Odd H → ∀ i : ℕ, ∀ X : Finset Blk,
      (∀ x ∈ X, x.lev = i) → X.card ≤ 2 →
      (∑ z ∈ pairs H i X, pairMajorant H (z.1-z.2)) / (H:ℝ)^6 ≤ C := by
  classical
  obtain ⟨C,hC,h⟩ := majorant_row
  refine ⟨2*C,by positivity,fun H hH i X hx hn => ?_⟩
  have hp : 0 < (H:ℝ) := by exact_mod_cast hH.pos
  rw [div_le_iff₀ (by positivity)]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ ((region H X) ×ˢ (region H X)))
    (fun z _ _ => majorant_nonneg hH (z.1-z.2))) ?_
  rw [Finset.sum_product]
  refine (Finset.sum_le_sum fun x _ => h H hH (region H X) x).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,region_card hH hx,Nat.cast_mul,Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show (X.card:ℝ) ≤ 2 by exact_mod_cast hn) (by positivity)) (by positivity)).trans_eq ?_
  ring

def adjusted (H : ℕ) (w : Kernels) (p : Fin 3) (z : Site) :=
  w p z * (radius H z : ℂ) ^ QEstimate.mult p / (pairMajorant H z : ℂ)

lemma adjusted_spec {H : ℕ} (hH : Odd H) {w : Kernels} {A : ℝ} (ha : 0 ≤ A)
    (hw : KernelBound H A w) (p : Fin 3) (z : Site) :
    ‖adjusted H w p z‖ ≤ A ∧ (pairMajorant H z : ℂ) * adjusted H w p z =
      w p z * (radius H z : ℂ)^QEstimate.mult p := by
  have hp := radius_pos hH z
  by_cases hz : ‖point H z‖ < 1
  · have hr : radius H z ≤ 1 := max_le hz.le
      (inv_le_one_of_one_le₀ (by exact_mod_cast hH.pos))
    have h₀ : 0 < pairMajorant H z := by rw [pairMajorant,if_pos hz]; positivity
    refine ⟨?_,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr h₀.ne')⟩
    have he : kernelExponent p ≤ (QEstimate.mult p:ℝ) + 11/4 := by
      fin_cases p <;> norm_num [kernelExponent,QEstimate.mult]
    rw [adjusted,norm_div,norm_mul,norm_pow,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg h₀.le,Real.norm_of_nonneg hp.le,pairMajorant,if_pos hz,
      Real.rpow_neg hp.le,div_inv_eq_mul,mul_assoc,← Real.rpow_natCast,← Real.rpow_add hp,mul_comm]
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hp hr he)
      (norm_nonneg _)).trans (hw p z).2
  simp [adjusted,(hw p z).1 (le_of_not_gt hz),ha]

end
end ConformalQFT.Lattice.Mesh
