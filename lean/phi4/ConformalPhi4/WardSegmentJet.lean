import ConformalPhi4.WardAverageJet

/-! Translation on a bounded segment of directions. Only the top
derivative needs a bound away from the zero field. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal ContDiff
namespace ConformalPhi4.BMS
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 1300000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Seminorm ℝ E}
  {f : E → ℂ} {x : E} {a b R : ℝ} {j : ℕ}

lemma tested_derivative (hf : ContDiff ℝ 9 f) (hj : j < 9) (x : E)
    (v : Fin j → E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ j f (s • x) v)
      (iteratedFDeriv ℝ (j+1) f (t • x) (Fin.cons x v)) t := by
  have h₁ := (hf.differentiable_iteratedFDeriv (m := j) (by exact_mod_cast hj)) (t • x)
  let T := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => E) ℂ v
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight x
  have h₂ : HasDerivAt (fun s : ℝ => s • x) x t := by
    have h := L.hasDerivAt (x := t)
    simp [L] at h
    exact h
  have h₃ := T.hasFDerivAt.comp_hasDerivAt t (h₁.hasFDerivAt.comp_hasDerivAt t h₂)
  rw [iteratedFDeriv_succ_apply_left,Fin.cons_zero,Fin.tail_cons]
  exact h₃

lemma sharp_segment (hf : ContDiff ℝ 9 f) (hj : j < 9)
    (hR : 0 < R) (hx : p x ≤ R) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₀ : sharp p (iteratedFDeriv ℝ j f 0) ≤ ENNReal.ofReal a)
    (h₁ : ∀ t ∈ Set.Icc (0:ℝ) 1,
      sharp p (iteratedFDeriv ℝ (j+1) f (t • x)) ≤ ENNReal.ofReal b)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    sharp p (iteratedFDeriv ℝ j f (t • x)) ≤ ENNReal.ofReal (a+R*b) := by
  refine iSup_le fun u => ENNReal.ofReal_le_ofReal ?_
  let v := fun i => (u i).val
  let g := fun s : ℝ => iteratedFDeriv ℝ j f (s • x) v
  have h₀' : ‖g 0‖ ≤ a := by
    unfold g
    rw [zero_smul]
    exact (ENNReal.ofReal_le_ofReal_iff ha).mp
      ((sharp_eval_le _ _ (fun i => (u i).property)).trans h₀)
  have h₁' (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) : ‖deriv g s‖ ≤ R*b := by
    rw [(tested_derivative hf hj x v s).deriv,iteratedFDeriv_succ_apply_left,Fin.cons_zero,Fin.tail_cons]
    have hw : ∀ i, p ((Fin.cons (R⁻¹ • x) v : Fin (j+1) → E) i) ≤ 1 := by
      intro i
      cases i using Fin.cases
      · rw [Fin.cons_zero,map_smul_eq_mul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),← div_eq_inv_mul]
        exact (div_le_one hR).mpr hx
      · rw [Fin.cons_succ]; exact (u _).property
    have h := (ENNReal.ofReal_le_ofReal_iff hb).mp
      ((sharp_eval_le _ _ hw).trans (h₁ _ hs))
    rw [iteratedFDeriv_succ_apply_left,Fin.cons_zero,Fin.tail_cons,map_smul,
      ContinuousMultilinearMap.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),
      inv_mul_le_iff₀ hR] at h
    exact h
  have h₂ := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := g)
    (fun s _ => (tested_derivative hf hj x v s).differentiableAt) h₁'
    (Set.left_mem_Icc.mpr zero_le_one) ht
  rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg ht.1] at h₂
  have h₃ := h₂.trans (mul_le_of_le_one_right (by positivity) ht.2)
  change ‖g t‖ ≤ _
  rw [← sub_add_cancel (g t) (g 0),add_comm a]
  exact (norm_add_le _ _).trans (add_le_add h₃ h₀')

end
end ConformalPhi4.BMS
