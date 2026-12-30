import ConformalQFT.MeshSchurSpatial

/-! Integrating the spatial bounds for a row of the covariance. For order
zero and one we dilate by `L`; from order two on the tail itself is integrable. -/

namespace ConformalQFT.Lattice.Mesh.Schur
open MeasureTheory Set ConformalPhi4

private noncomputable def low (z : R3) :=
  (Metric.ball (0:R3) 42).indicator (fun u => 41^2 * ‖u‖^(-(2:ℝ))) z

private noncomputable def high (z : R3) := reach z ^ (-(10/3:ℝ))

private lemma low_nonneg (z : R3) : 0 ≤ low z :=
  indicator_nonneg (fun _ _ => by positivity) _

private lemma high_nonneg (z : R3) : 0 ≤ high z :=
  Real.rpow_nonneg (zero_le_one.trans (reach_one _)) _

private lemma low_int : Integrable low := by
  apply IntegrableOn.integrable_indicator _ measurableSet_ball
  refine integrableOn_ball_of_norm_le_rpow (C := 41^2) (α := 2)
    (by simp [R3]) (by norm_num [R3]) (ae_of_all _ fun z => ?_) ?_
  · rw [Real.norm_of_nonneg (by positivity)]
  · exact (show Measurable (fun u : R3 => 41^2 * ‖u‖^(-(2:ℝ))) by fun_prop).aestronglyMeasurable

private lemma high_int : Integrable high := by
  have hi : Integrable (fun z : R3 => (1+‖z‖)^(-(10/3:ℝ))) :=
    integrable_one_add_norm (by norm_num [R3])
  have hm : Measurable high := by unfold high reach; fun_prop
  refine (hi.const_mul ((42:ℝ)^(10/3:ℝ))).mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  have he : (1+‖z‖)/42 ≤ reach z := by
    have h : ‖z‖/41 ≤ reach z := le_max_right ..
    linarith [reach_one z]
  rw [Real.norm_of_nonneg (high_nonneg z)]
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) he (by norm_num : -(10/3:ℝ) ≤ 0)).trans_eq ?_
  rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 42),
    div_inv_eq_mul, mul_comm]

/-- The low order singularity is bounded by an inverse square after dilation;
this comparison is only needed off the diagonal. -/
private lemma low_le {L q : ℝ} (hL : 0 < L) (hq : q ∈ Icc (0:ℝ) 2)
    {z : R3} (hz : z ≠ 0) (hr : ‖z‖ ≤ 41*L) :
    reach z ^ (-q) ≤ L^(-q) * low (L⁻¹ • z) := by
  have hu : 0 < ‖L⁻¹ • z‖ := norm_pos_iff.mpr (smul_ne_zero (inv_ne_zero hL.ne') hz)
  have hv : ‖L⁻¹ • z‖ ≤ 41 := by
    rw [norm_smul_of_nonneg (inv_nonneg.mpr hL.le), inv_mul_le_iff₀ hL, mul_comm]
    exact hr
  have hp := zero_lt_one.trans_le (reach_one z)
  have he : L / reach z ≤ 41 / ‖L⁻¹ • z‖ := by
    rw [div_le_div_iff₀ hp hu, norm_smul_of_nonneg (inv_nonneg.mpr hL.le),
      mul_inv_cancel_left₀ hL.ne']
    linarith [show ‖z‖/41 ≤ reach z from le_max_right ..]
  have hb : L⁻¹ • z ∈ Metric.ball (0:R3) 42 := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  rw [low, indicator_of_mem hb, Real.rpow_neg hu.le, Real.rpow_two, ← div_eq_mul_inv, ← div_pow]
  calc
    _ = L^(-q) * (L / reach z)^q := by
      rw [Real.div_rpow hL.le hp.le, Real.rpow_neg hL.le, Real.rpow_neg hp.le]
      field_simp
    _ ≤ L^(-q) * (41 / ‖L⁻¹ • z‖)^q :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) he hq.1) (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_two (41 / ‖L⁻¹ • z‖)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le ((one_le_div hu).mpr hv) hq.2) (by positivity)

private lemma scaled_majorant {s L : ℝ} (hs : s ∈ Ioc (3/4:ℝ) (4/5)) (hL : 1 ≤ L)
    (j : ℕ) {z : R3} (hz : z ≠ 0) (hr : ‖z‖ ≤ 41*L) :
    let T := if 2 ≤ j then (1:ℝ) else L
    reach z ^ (-(3-2*s+(j:ℝ))) ≤ T^(-(3-2*s)) * (low + high) (T⁻¹ • z) := by
  dsimp only
  split
  · rename_i hj
    have hj' : 2 ≤ (j:ℝ) := by exact_mod_cast hj
    rw [Real.one_rpow, one_mul, inv_one, one_smul, Pi.add_apply]
    refine le_trans ?_ (le_add_of_nonneg_left (low_nonneg z))
    exact Real.rpow_le_rpow_of_exponent_le (reach_one _) (by linarith [hs.2])
  · have hl := zero_lt_one.trans_le hL
    have hq : 3-2*s ∈ Icc (0:ℝ) 2 := by constructor <;> linarith [hs.1, hs.2]
    refine (Real.rpow_le_rpow_of_exponent_le (reach_one z)
      (show -(3-2*s+(j:ℝ)) ≤ -(3-2*s) by linarith [Nat.cast_nonneg (α := ℝ) j])).trans ?_
    exact (low_le hl hq hz hr).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (high_nonneg _)) (by positivity))

lemma row_bound :
    ∃ M ≥ (1:ℝ), ∀ s ∈ Ioc (3/4:ℝ) (4/5), ∀ L ≥ (1:ℝ), ∀ j : ℕ,
      ∀ A ≥ (0:ℝ), ∀ x : R3, ∀ f : R3 → ℝ, Continuous f →
      (∀ y, |f y| ≤ A * reach (x-y)^(-(3-2*s+(j:ℝ)))) →
      (∀ y, 41*L < ‖x-y‖ → f y = 0) →
      Integrable f ∧ (∫ y, |f y|) ≤ A*M * (if 2 ≤ j then 1 else L^(2*s)) := by
  let W := low + high
  have hi : Integrable W := low_int.add high_int
  have hw (z) : 0 ≤ W z := add_nonneg (low_nonneg _) (high_nonneg _)
  refine ⟨1 + |∫ z, W z|, le_add_of_nonneg_right (abs_nonneg _),
    fun s hs L hL j A hA x f hf hb hz => ?_⟩
  let T := if 2 ≤ j then (1:ℝ) else L
  have ht : 0 < T := by unfold T; split <;> linarith
  let g (y : R3) := A * T^(-(3-2*s)) * W (T⁻¹ • (x-y))
  have hg : Integrable g := ((hi.comp_smul (inv_ne_zero ht.ne')).comp_sub_left x).const_mul _
  have hle : ∀ᵐ y, ‖f y‖ ≤ g y := by
    filter_upwards [MeasureTheory.volume.ae_ne x] with y hy
    rw [Real.norm_eq_abs]
    by_cases h : ‖x-y‖ ≤ 41*L
    · unfold g
      rw [mul_assoc]
      exact (hb y).trans (mul_le_mul_of_nonneg_left
        (scaled_majorant hs hL j (sub_ne_zero.mpr hy.symm) h) hA)
    · rw [hz y (lt_of_not_ge h), abs_zero]
      exact mul_nonneg (by positivity) (hw _)
  have hfi := hg.mono' hf.aestronglyMeasurable hle
  refine ⟨hfi, (integral_mono_ae hfi.abs hg hle).trans ?_⟩
  have he : (∫ y, g y) = A * (∫ z, W z) * T^(2*s) := by
    unfold g
    rw [integral_const_mul, integral_sub_left_eq_self (fun z => W (T⁻¹ • z)),
      Measure.integral_comp_smul_of_nonneg MeasureTheory.volume W T⁻¹ (hR := inv_nonneg.mpr ht.le),
      show Module.finrank ℝ R3 = 3 by simp [R3], smul_eq_mul, inv_pow, inv_inv,
      ← Real.rpow_natCast T 3]
    rw [show T^(2*s) = T^(-(3-2*s)) * T^((3:ℕ):ℝ) by
      rw [← Real.rpow_add ht]; congr 1; push_cast; ring]
    ring
  rw [he, show (if 2 ≤ j then (1:ℝ) else L^(2*s)) = T^(2*s) by
    unfold T; split <;> simp]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)) hA) (by positivity)

end ConformalQFT.Lattice.Mesh.Schur
