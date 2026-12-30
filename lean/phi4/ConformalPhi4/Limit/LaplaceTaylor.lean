import ConformalPhi4.Limit.ScaleFamily

/-! 一条实直线上的 Laplace 展开。两端指数矩同时控制线性项与二阶误差。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Abstract (lap HasExp)
variable {v : Law} [IsProbabilityMeasure v] {f k : Test} {h B : ℝ}

lemma exp_error (x : ℝ) :
    |Real.exp x - 1 - x| ≤ |x|^2 * Real.exp |x| := by
  have h := Real.add_one_le_exp x
  have h' := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h'
  have hx : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg (by linarith : 0 ≤ Real.exp x - 1),abs_of_nonneg hx]
      linarith
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hx)),abs_of_nonpos hx]
    exact (show -(Real.exp x-1) ≤ -x by linarith).trans
      (le_mul_of_one_le_right (neg_nonneg.mpr hx) (Real.one_le_exp_iff.mpr (neg_nonneg.mpr hx)))
  rw [abs_of_nonneg (by linarith : 0 ≤ Real.exp x - 1 - x),sq,mul_assoc]
  exact (show Real.exp x - 1 - x ≤ x*(Real.exp x-1) by linarith).trans
    ((le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)))

lemma exp_error_scaled (x y : ℝ) (hh : |h| ≤ 1) :
    |Real.exp (x+h*y) - Real.exp x - h * (y * Real.exp x)| ≤
      h^2 * (Real.exp (x+3*y) + Real.exp (x+(-3)*y)) := by
  have hy : |y| ≤ Real.exp |y| :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have he : Real.exp (3*|y|) ≤ Real.exp (3*y) + Real.exp (-3*y) := by
    rcases le_total 0 y with hy|hy
    · rw [abs_of_nonneg hy]; exact le_add_of_nonneg_right (Real.exp_pos _).le
    rw [abs_of_nonpos hy,mul_neg,← neg_mul]; exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hb : |h*y|^2 * Real.exp |h*y| ≤ h^2 * Real.exp (3*|y|) := by
    rw [abs_mul,mul_pow,sq_abs,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hy 2)
      (Real.exp_le_exp.mpr (mul_le_of_le_one_left (abs_nonneg _) hh)) (Real.exp_pos _).le
      (sq_nonneg _)).trans_eq ?_
    rw [sq,← Real.exp_add,← Real.exp_add]; congr 1; ring
  rw [Real.exp_add,show Real.exp x * Real.exp (h*y) - Real.exp x - h*(y*Real.exp x) =
    Real.exp x * (Real.exp (h*y)-1-h*y) by ring,abs_mul,abs_of_pos (Real.exp_pos x)]
  refine (mul_le_mul_of_nonneg_left ((exp_error _).trans
    (hb.trans (mul_le_mul_of_nonneg_left he (sq_nonneg _)))) (Real.exp_pos _).le).trans_eq ?_
  rw [Real.exp_add,Real.exp_add]; ring

lemma mixed_int (hv : HasExp v) (hf : HasCompactSupport f) (hk : HasCompactSupport k) :
    Integrable (fun φ => φ k * Real.exp (φ f)) v := by
  have hx : WeakLim (fun _ : Unit => v) (pure ()) v := fun _ => tendsto_const_nhds
  have hy : LaplaceLimit (fun _ : Unit => v) (pure ()) (lap v) :=
    ⟨fun _ => hv,fun _ _ => tendsto_const_nhds⟩
  exact (hy.mixed hx hf hk).1

lemma line_cs (hf : HasCompactSupport f) (hk : HasCompactSupport k) (c : ℝ) :
    HasCompactSupport (f + c • k : Test) :=
  hf.add (HasCompactSupport.smul_left (f := fun _ => c) hk)

theorem lap_error (hv : HasExp v) (hf : HasCompactSupport f) (hk : HasCompactSupport k)
    (hb : ∀ c : ℝ, |c| ≤ 3 → lap v (f+c • k) ≤ B) (hh : |h| ≤ 1) :
    |lap v (f+h • k) - lap v f - h * mixedMoment v f k| ≤ h^2 * (B+B) := by
  let U := fun (c : ℝ) (φ : Field R3) => Real.exp (φ (f+c • k))
  have hi (c) : Integrable (U c) v := hv _ (line_cs hf hk c)
  let G := fun φ => U h φ - Real.exp (φ f) - h * (φ k * Real.exp (φ f))
  have he : lap v (f+h • k) - lap v f - h * mixedMoment v f k = ∫ φ, G φ ∂v := by
    unfold G
    have ih : Integrable (fun φ => U h φ - Real.exp (φ f)) v := (hi h).sub (hv _ hf)
    rw [integral_sub ih ((mixed_int hv hf hk).const_mul h),
      integral_sub (hi h) (hv _ hf),integral_const_mul]
    rfl
  rw [he,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (((hi 3).add (hi (-3))).const_mul (h^2))
    (ae_of_all _ fun φ => ?_)).trans ?_
  · simpa [G,U] using exp_error_scaled (φ f) (φ k) hh
  simp only [Pi.add_apply,integral_const_mul,integral_add (hi 3) (hi (-3))]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (hb 3 (by norm_num)) (hb (-3) (by norm_num))) (sq_nonneg _)

omit [IsProbabilityMeasure v] in
theorem mixed_bound (hv : HasExp v) (hf : HasCompactSupport f) (hk : HasCompactSupport k)
    (hb : ∀ c : ℝ, |c| ≤ 3 → lap v (f+c • k) ≤ B) :
    |mixedMoment v f k| ≤ B+B := by
  have hi (c) := hv _ (line_cs hf hk c)
  rw [mixedMoment,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hi 1).add (hi (-1))) (ae_of_all _ fun φ => ?_)).trans ?_
  · have hy : |φ k| ≤ Real.exp |φ k| :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    simp only [norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Pi.add_apply,map_add,
      map_smul,smul_eq_mul,one_mul,neg_mul]
    refine (mul_le_mul_of_nonneg_right hy (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,add_comm]
    rcases le_total 0 (φ k) with h|h
    · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (Real.exp_pos _).le
    rw [abs_of_nonpos h]; exact le_add_of_nonneg_left (Real.exp_pos _).le
  simp only [Pi.add_apply]
  rw [integral_add (hi 1) (hi (-1))]
  exact add_le_add (hb 1 (by norm_num)) (hb (-1) (by norm_num))

end
end ConformalPhi4.Limit
