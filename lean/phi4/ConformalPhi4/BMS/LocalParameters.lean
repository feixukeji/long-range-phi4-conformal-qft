import ConformalPhi4.BMS.Potential
import ConformalPhi4.BMS.TaylorFluctuation
import ConformalPhi4.BMSBudget

/-! 附录 A：耦合盒、两个半径和调节子强度的同时选取。
质量只在最宽的 δ = 1/6 盒上估计。 -/

open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Order
open Flow Flow.FC Tiling GaussianSquare
noncomputable section
set_option maxHeartbeats 800000

variable {σ L : ℕ} {K A ε d κ κ' c η : ℝ}

theorem fluctuation_strength_bounds (hl : 1 ≤ L) (he : ε ∈ Set.Ioc (0:ℝ) 1)
    (hk' : κ' ∈ Set.Ioc 0 κ) :
    κ' * (L:ℝ)^(-2:ℝ) ≤ fluctuationStrength L ε κ' ∧
    fluctuationStrength L ε κ' ≤ κ := by
  have h : 1 ≤ (L:ℝ) := by exact_mod_cast hl
  exact ⟨mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h
    (by linarith [he.2])) hk'.1.le,
    (mul_le_of_le_one_right hk'.1.le
      (Real.rpow_le_one_of_one_le_of_nonpos h (by linarith [he.1]))).trans hk'.2⟩

theorem reference_bounds (hl : 1 ≤ L) (he : ε ∈ Set.Ioc (0:ℝ) 1) :
    0 < referenceRadius L ε ∧ referenceRadius L ε ≤ L := by
  have h : 1 ≤ (L:ℝ) := by exact_mod_cast hl
  exact ⟨Real.rpow_pos_of_pos (zero_lt_one.trans_le h) _,
    (Real.rpow_le_rpow_of_exponent_le h (by linarith [he.2] : (3+ε)/4 ≤ 1)).trans_eq
      (Real.rpow_one _)⟩

theorem radius_fourth (hd : 0 < d) (c : ℝ) :
    d * (activityRadius c d)^4 = c^4 := by
  rw [activityRadius,mul_pow,← Real.rpow_mul_natCast hd.le,
    show (-(1/4):ℝ)*(↑(4:ℕ)) = -1 by norm_num,Real.rpow_neg_one]
  field_simp

/-- 一次缩小 ε 的上界即可吸收任意事先固定的常数和质量伸缩。 -/
theorem local_threshold {δ : ℝ} (hA : 0 < A) (hl : 1 ≤ L) (hδ : 0 < δ) :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧ A*e ≤ 1 ∧ (L:ℝ)^e ≤ 2 ∧
      ∀ ε ∈ Set.Ioc (0:ℝ) e, ∀ d ∈ Set.Ioc (0:ℝ) (A*ε),
        d ≤ δ ∧ d ≤ 1 ∧ (L:ℝ)^2 * (A * d^(2-1/6:ℝ)) ≤ d := by
  have h : 1 ≤ (L:ℝ) := by exact_mod_cast hl
  have ht : Tendsto (fun e : ℝ => (L:ℝ)^e) (𝓝[>] 0) (𝓝 1) := by
    have hp := zero_lt_one.trans_le h
    have hc : Continuous (fun e : ℝ => (L:ℝ)^e) :=
      continuous_const.rpow continuous_id (fun _ => Or.inl hp.ne')
    simpa only [Real.rpow_zero] using (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  obtain ⟨z,hz,hz'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (eventually_power_le ((L:ℝ)^2 * A) one_pos (by norm_num : (1:ℝ) < 2-1/6))
  have ht' : Tendsto (fun e : ℝ => A*e) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds).const_mul A
  obtain ⟨e,he,he',ha,hz₁,hδ₁,hL⟩ := (eventually_mem_nhdsWithin.and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1))).and
      ((ht'.eventually_le_const one_pos).and ((ht'.eventually_le_const hz).and
        ((ht'.eventually_le_const hδ).and (ht.eventually_le_const (by norm_num : (1:ℝ)<2))))))).exists
  refine ⟨e,he,he',ha,hL,fun ε hε d hd => ?_⟩
  have hm := hd.2.trans (mul_le_mul_of_nonneg_left hε.2 hA.le)
  refine ⟨hm.trans hδ₁,hm.trans ha,?_⟩
  have hsmall : (L:ℝ)^2*A*d^(2-1/6:ℝ) ≤ 1*d^(1:ℝ) := hz' ⟨hd.1,hm.trans hz₁⟩
  simpa only [mul_assoc,Real.rpow_one,one_mul] using hsmall

theorem local_couplings (hl : 1 ≤ L) (he : ε ∈ Set.Ioc (0:ℝ) 1)
    (hL : (L:ℝ)^ε ≤ 2) (hd : 0 < d) (hm : (L:ℝ)^2 * (A*d^(2-1/6:ℝ)) ≤ d)
    {g m : ℂ} (hu : InCouplingRange A d (1/6) g m) :
    d/2 ≤ g.re ∧ ‖g‖ ≤ 3*d ∧ ‖m‖ ≤ d ∧
    d/2 ≤ (((L:ℝ)^ε : ℝ) * g : ℂ).re ∧ ‖(((L:ℝ)^ε : ℝ) * g : ℂ)‖ ≤ 3*d ∧
    ‖(((L:ℝ)^((3+ε)/2) : ℝ) * m : ℂ)‖ ≤ d := by
  have h : 1 ≤ (L:ℝ) := by exact_mod_cast hl
  have h₁ := Real.one_le_rpow h he.1.le
  have hr : d/2 ≤ g.re := by
    have hv := (Complex.abs_re_le_norm (g-(d:ℂ))).trans hu.1
    rw [Complex.sub_re,Complex.ofReal_re] at hv
    linarith [(abs_le.mp hv).1]
  have hg : ‖g‖ ≤ 3*d/2 := by
    have hv := norm_sub_norm_le g (d:ℂ)
    rw [Complex.norm_real,Real.norm_of_nonneg hd.le] at hv
    linarith [hu.1]
  have hμ := (mul_le_mul_of_nonneg_left hu.2 (sq_nonneg (L:ℝ))).trans hm
  refine ⟨hr,by linarith,(le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ h)).trans hμ,
    ?_,?_,?_⟩
  · rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact hr.trans (le_mul_of_one_le_left (by linarith) h₁)
  · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hL (norm_nonneg g)]
  · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le h
      (by linarith [he.2] : (3+ε)/2 ≤ 2)).trans_eq (Real.rpow_two _)) (norm_nonneg m)).trans hμ

theorem local_variances (hl : 1 ≤ L) (he : ε ∈ Set.Ioc (0:ℝ) 1)
    (D : CovarianceData K σ L ε) {B : ℝ} (hB : K ≤ B) :
    |(D.C : E3 → ℝ) 0| ≤ B ∧ |(L:ℝ)^(-(3-ε)/2) * (D.Cp : E3 → ℝ) 0| ≤ B ∧
      |(D.Cp : E3 → ℝ) 0| ≤ B := by
  have hu := D.shortDistance 0 (zeroIndex 2).property 0 (by simp [euclideanLength])
  simp only [pa_zero] at hu
  refine ⟨hu.1.trans hB,?_,hu.2.trans hB⟩
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (L:ℝ)^(-(3-ε)/2))]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hl) (by linarith [he.2]))).trans
    (hu.2.trans hB)

end
end ConformalPhi4.BMS.Order
