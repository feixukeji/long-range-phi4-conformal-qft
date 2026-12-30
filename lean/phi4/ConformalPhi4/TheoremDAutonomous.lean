import ConformalPhi4.TheoremDMass

/-! §2.2 and Appendix A, C1–C5. The same covariance at the two successive scales. -/

open MeasureTheory Filter Finset
namespace ConformalPhi4.Flow.FC.DCutoff
noncomputable section
open BMS

variable (D : DCutoff)

lemma u_cont : Continuous D.u := Cov141.cv_cont D.smooth.continuous D.support

theorem autonomous_split {p L : ℝ} (hp : 1 ≤ p) (hl : 0 < L) (x : R3) :
    Cov141.PU p D.u 0 1 x = Cov141.PU p D.u L⁻¹ 1 x +
      L^(-p) * Cov141.PU p D.u 0 1 (L⁻¹ • x) := by
  rw [Cov141.PU_scale hl le_rfl zero_le_one,zero_div,one_div,add_comm]
  exact (Cov141.PU_add hp D.u_cont _ _ _ x).symm

lemma radial_integral {p r t : ℝ} (hp : 1 ≤ p) (hr : 0 < r) (hr' : r < 1)
    (ht : r ≤ t) {y : R3} (hy : ‖y‖ = 1) :
    |Cov141.PU p D.u r t y| ≤ D.supD [] := by
  have he : Cov141.PU p D.u r t y = Cov141.PU p D.u r (min t 1) y := by
    by_cases h : t ≤ 1
    · rw [min_eq_left h]
    rw [min_eq_right (le_of_not_ge h),← Cov141.PU_add hp D.u_cont r 1 t]
    suffices hz : Cov141.PU p D.u 1 t y = 0 by rw [hz,add_zero]
    rw [Cov141.PU,intervalIntegral.integral_of_le (le_of_not_ge h)]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    change τ^(p-1) * D.u (τ • y) = 0
    rw [D.u_support _ ?_,mul_zero]
    rw [norm_smul,hy,mul_one,Real.norm_of_nonneg (zero_le_one.trans hτ.1.le)]
    exact hτ.1.le
  have hrt := le_min ht hr'.le
  rw [he,Cov141.PU,← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := D.supD []) ?_).trans ?_
  · intro τ hτ
    rw [Set.uIoc_of_le hrt] at hτ
    have ht₀ := hr.le.trans hτ.1.le
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg ht₀ _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (Real.rpow_le_one ht₀
      (hτ.2.trans (min_le_right _ _)) (by linarith))).trans ?_
    have h := CD.le_supAbs D.shell_compact (WithLp.ofLp (τ • y))
    rw [D.shell_eq] at h
    exact h
  · rw [abs_of_nonneg (sub_nonneg.mpr hrt)]
    exact mul_le_of_le_one_right (D.supD_nonneg _) (by linarith [min_le_right t 1])

theorem scaled_band {p L : ℝ} (hp : 1 ≤ p) (hl : 1 ≤ L) {x : R3} (hx : x ≠ 0)
    (hx' : ‖x‖ < 1) :
    |L^p * Cov141.PU p D.u L⁻¹ 1 (L • x)| ≤ D.supD [] * ‖x‖^(-p) := by
  have hL := zero_lt_one.trans_le hl
  have hr := norm_pos_iff.mpr hx
  have ht := le_mul_of_one_le_left hr.le hl
  have h₁ := Cov141.PU_scale (p := p) (u := D.u) (inv_pos.mpr hL)
    (inv_pos.mpr hL).le (inv_le_one_of_one_le₀ hl) x
  rw [inv_inv,Real.inv_rpow hL.le,Real.rpow_neg hL.le,inv_inv,div_self (inv_pos.mpr hL).ne',
    one_div,inv_inv] at h₁
  have h₂ := Cov141.PU_scale (p := p) (u := D.u) hr hr.le ht x
  rw [div_self hr.ne',mul_div_cancel_right₀ _ hr.ne'] at h₂
  rw [h₁,← h₂,abs_mul,abs_of_nonneg (Real.rpow_nonneg hr.le _),mul_comm]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hr.le _)
  exact D.radial_integral hp hr hx' ht (by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),inv_mul_cancel₀ hr.ne'])

private lemma length_sum {u v : MultiIndex} (hu : u ≠ 0) (hv : v ≠ 0) :
    2 ≤ (wd (u+v)).length := by
  have h (w : MultiIndex) (hw : w ≠ 0) : 1 ≤ w 0 + w 1 + w 2 := by
    by_contra hn
    exact hw (funext fun i => by fin_cases i <;> simp <;> omega)
  rw [wd_len]
  simp only [Pi.add_apply]
  have := h u hu
  have := h v hv
  omega

set_option maxHeartbeats 1200000 in
/-- The constant is fixed before L and ε. Both C and C⁺ are exactly P_{0,1}. -/
theorem autonomous_data (σ : ℕ) :
    ∃ K₁ > 0, ∀ L : ℕ, 1 ≤ L → ∀ ε ∈ Set.Icc (0:ℝ) (1/5),
      ∃ C : CovarianceData K₁ σ L ε,
        (C.Γ : E3 → ℝ) = (fun x => D.P (scalingDimension ε) (L:ℝ)⁻¹ 1 (euclid x)) ∧
        (C.C : E3 → ℝ) = (fun x => D.P (scalingDimension ε) 0 1 (euclid x)) ∧
        C.Cp = C.C ∧ Nonempty (FluctuationLaw C) := by
  let S := (mi σ).filter (· ≠ 0)
  let A := ∑ u ∈ S, ∑ v ∈ S, 3 * D.massD (wd (u+v))
  let B := ∑ u ∈ S, D.supD (wd (u+u))
  let C₂ := ∑ u ∈ mi 2, D.supD (wd u)
  let K := 1 + A + B + C₂ + D.massD [] + D.supD []
  have ha : 0 ≤ A := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (by norm_num) (D.massD_nonneg _)
  have hb : 0 ≤ B := sum_nonneg fun _ _ => D.supD_nonneg _
  have hc : 0 ≤ C₂ := sum_nonneg fun _ _ => D.supD_nonneg _
  have hm := D.massD_nonneg []
  have hd := D.supD_nonneg []
  have hdK : D.supD [] ≤ K := by unfold K; linarith
  refine ⟨K,by unfold K; linarith,fun L hL ε hε => ?_⟩
  let p := 2*scalingDimension ε
  have hpe : p = (3-ε)/2 := by unfold p scalingDimension; ring
  have hp₁ : 7/5 ≤ p := by linarith [hε.2]
  have hp₂ : p ≤ 3/2 := by linarith [hε.1]
  have hp : 1 ≤ p := by linarith
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have hlp := zero_lt_one.trans_le hl
  have hs := inv_pos.mpr hlp
  have hs₁ := inv_le_one_of_one_le₀ hl
  let Γ := D.shellIntegral hp hs.le
  let C := D.shellIntegral hp (s := 0) le_rfl
  have hΓ (x) : (Γ : E3 → ℝ) x = D.P (scalingDimension ε) (L:ℝ)⁻¹ 1 (euclid x) :=
    D.shell_value hp hs.le hs₁ x
  have hC (x) : (C : E3 → ℝ) x = D.P (scalingDimension ε) 0 1 (euclid x) :=
    D.shell_value hp le_rfl zero_le_one x
  have hR (i x) : (C : E3 → ℝ) (reflectE i x) = (C : E3 → ℝ) x := by
    rw [hC,hC]
    exact D.P_invariant _ _ _ (reflectCoordIso i) (euclid x)
  let data : CovarianceData K σ L ε := by
    refine ⟨Γ,C,C,?_,?_,?_,?_,?_,?_,?_,?_,hR,hR,?_,?_⟩
    · intro T r
      simp only [hΓ]
      exact D.band_positive _ hs hs₁ T r
    · intro i x
      rw [hΓ,hΓ]
      exact D.P_invariant _ _ _ (reflectCoordIso i) (euclid x)
    · intro x hx
      rw [hΓ]
      apply D.P_support _ _ hs.le hs₁
      rw [← div_eq_inv_mul,le_div_iff₀ hlp,one_mul]; exact hx
    · refine le_trans (b := A) (sum_le_sum fun u hu => sum_le_sum fun v hv => ?_) (by unfold K; linarith)
      rw [pa_wd]
      exact D.shell_mass_D2 hp hs hp₁ hs₁ _ (length_sum (mem_filter.mp hu).2 (mem_filter.mp hv).2)
    · refine le_trans (b := B) (sum_le_sum fun u _ => ?_) (by unfold K; linarith)
      rw [pa_wd]
      exact D.shell_bound hp hs.le hs₁ _ _
    · have h := D.shell_mass hp hl hp₂
      rw [show 3-p = (3+ε)/2 by linarith] at h
      exact h.trans (mul_le_mul_of_nonneg_right (by unfold K; linarith) (Real.rpow_nonneg hlp.le _))
    · exact (le_abs_self _).trans ((D.shell_bound hp hs.le hs₁ [] 0).trans hdK)
    · intro x
      rw [hC,hΓ,hC,map_smul,show -(3-ε)/2 = -p by linarith]
      exact D.autonomous_split hp hlp _
    · intro u hu x _
      have ht : D.supD (wd u) ≤ C₂ := single_le_sum (f := fun v => D.supD (wd v))
        (fun _ _ => D.supD_nonneg _) hu
      rw [pa_wd]
      have hh := (D.shell_bound hp le_rfl zero_le_one (wd u) x).trans
        (ht.trans (show C₂ ≤ K by unfold K; linarith))
      exact ⟨hh,hh⟩
    · intro x hx hx'
      rw [hΓ,map_smul,← hpe,show -(3-ε)/2 = -p by linarith]
      have hn : euclid x ≠ 0 := fun h => hx (euclid.injective (h.trans (map_zero _).symm))
      exact (D.scaled_band hp hl hn hx').trans
        (mul_le_mul_of_nonneg_right hdK (Real.rpow_nonneg (norm_nonneg _) _))
  obtain ⟨μ,hμ,hg,h₀,hcov⟩ := D.exists_band_law (scalingDimension ε) hs hs₁
  exact ⟨data,funext hΓ,funext hC,rfl,⟨⟨μ,hμ,hg,h₀,fun x y => (hcov x y).trans (hΓ _).symm⟩⟩⟩

end
end ConformalPhi4.Flow.FC.DCutoff
