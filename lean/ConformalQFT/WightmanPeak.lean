import ConformalQFT.WightmanMollifier

/-! Recover a pointwise estimate from a family of estimates on averages.
Maximizing a distance-weighted norm makes the Schwarz estimate on a
small ball relative to the value at its center. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1350000
variable {n : ℕ} {z : Points n} {ρ r : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Points n → H}

lemma rotate_small (hr : 0 ≤ r) {a : Sites n} (ha : ∀ i, ‖a i‖ ≤ r) : ‖rotate a‖ ≤ r := by
  refine (pi_norm_le_iff_of_nonneg hr).mpr fun i => (pi_norm_le_iff_of_nonneg hr).mpr fun j => ?_
  have h := (PiLp.norm_apply_le (a i) j).trans (ha i)
  fin_cases j <;> simpa [rotate,wick] using h

lemma average_error (hr : 0 < r) (h : ∀ y, dist y z ≤ r →
    ContinuousAt F y ∧ dist (F y) (F z) ≤ ‖F z‖/2) :
    ‖F z‖ ≤ 2 * ‖average (smoothTests n hr) F z‖ := by
  let w := testProduct (smoothTests n hr)
  have hi : Integrable w := prod_int _
  have hm : ∫ a, w a = 1 := smooth_mass n hr
  have hs (a : Sites n) (ha : a ∈ tsupport w) : dist (rotate a+z) z ≤ r := by
    rw [dist_eq_norm,add_sub_cancel_right]
    exact rotate_small hr.le (prod_near hr.le (smooth_local n hr) ha)
  have h₁ : Integrable (fun a => w a • F (rotate a+z)) :=
    integrable_weighted (prod_continuous _) (prod_compact hr.le (smooth_local _ hr))
      (fun a ha => (h _ (hs a ha)).1.comp (f := fun b => rotate b+z) (by fun_prop))
  have h₂ : ‖average (smoothTests n hr) F z - F z‖ ≤ ‖F z‖/2 := by
    have he : (∫ a, w a • F z) = F z := by rw [integral_smul_const,hm,one_smul]
    calc
      _ = ‖∫ a, w a • F (rotate a+z) - w a • F z‖ := by
        rw [integral_sub h₁ (hi.smul_const _),he]; rfl
      _ ≤ ∫ a, w a * (‖F z‖/2) := by
        refine norm_integral_le_of_norm_le (hi.mul_const _) (ae_of_all _ fun a => ?_)
        by_cases ha : a ∈ tsupport w
        · have hp : 0 ≤ w a := smooth_pos hr _
          rw [← smul_sub,norm_smul,Real.norm_of_nonneg hp,← dist_eq_norm]
          exact mul_le_mul_of_nonneg_left (h _ (hs a ha)).2 hp
        simp [image_eq_zero_of_notMem_tsupport ha]
      _ = _ := by rw [integral_mul_const,hm,one_mul]
  rw [norm_sub_rev] at h₂
  linarith [norm_sub_norm_le (F z) (average (smoothTests n hr) F z)]

def shrink (n : ℕ) : ℝ := 8 * 2^(n+1)

lemma shrink_ge (n : ℕ) : 8 ≤ shrink n :=
  le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))

omit [CompleteSpace H] in
private lemma at_peak {w : Points n} (hw : dist w z < ρ)
    (hd : AnalyticOnNhd ℂ F (Metric.closedBall z ρ))
    (hm : ∀ y ∈ Metric.closedBall z ρ, (ρ-dist y z)^(n+1)*‖F y‖ ≤ (ρ-dist w z)^(n+1)*‖F w‖)
    {y : Points n} (hy : dist y w ≤ (ρ-dist w z)/shrink n) :
    ContinuousAt F y ∧ dist (F y) (F w) ≤ ‖F w‖/2 := by
  let d := ρ-dist w z
  have hd' : 0 < d := sub_pos.mpr hw
  have hp : 0 < shrink n := by linarith [shrink_ge n]
  have hr : d/shrink n < d/2 := div_lt_div_of_pos_left hd' (by norm_num) (by linarith [shrink_ge n])
  have ht (u : Points n) (hu : u ∈ Metric.ball w (d/2)) : d/2 ≤ ρ-dist u z := by
    rw [Metric.mem_ball] at hu
    unfold d at *
    linarith [dist_triangle u w z]
  have hs : Metric.ball w (d/2) ⊆ Metric.closedBall z ρ :=
    fun u hu => Metric.mem_closedBall.mpr (by linarith [ht u hu])
  have hmem : y ∈ Metric.ball w (d/2) := Metric.mem_ball.mpr (hy.trans_lt hr)
  refine ⟨(hd _ (hs hmem)).continuousAt,?_⟩
  have hb (u : Points n) (hu : u ∈ Metric.ball w (d/2)) :
      ‖F u‖ ≤ 2^(n+1)*‖F w‖ := by
    apply le_of_mul_le_mul_left _ (show 0 < (d/2)^(n+1) by positivity)
    rw [← mul_assoc,← mul_pow,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (ht _ hu) _)
      (norm_nonneg _)).trans (hm u (hs hu))
  have hh := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hd.differentiableOn.mono hs)
    (R₂ := 2*(2^(n+1)*‖F w‖)) (fun u hu => ?_) hmem
  · refine hh.trans ((mul_le_mul_of_nonneg_left hy (by positivity)).trans_eq ?_)
    change _ * (d/shrink n) = _
    unfold shrink
    field_simp
    ring
  rw [Metric.mem_closedBall,dist_eq_norm,two_mul]
  exact (norm_sub_le ..).trans (add_le_add (hb _ hu) (hb _ (Metric.mem_ball_self (by positivity))))

lemma peak_bound {C : ℝ} (hC : 0 ≤ C) (hρ : 0 < ρ)
    (hd : AnalyticOnNhd ℂ F (Metric.closedBall z ρ))
    (hb : ∀ w ∈ Metric.closedBall z ρ, ∀ r : ℝ, ∀ hr : 0 < r, r ≤ ρ →
      r^(n+1) * ‖average (smoothTests n hr) F w‖ ≤ C) :
    ρ^(n+1) * ‖F z‖ ≤ 2 * shrink n^(n+1) * C := by
  let P (y : Points n) := (ρ-dist y z)^(n+1)*‖F y‖
  have h₀ : z ∈ Metric.closedBall z ρ := Metric.mem_closedBall_self hρ.le
  have hc : ContinuousOn P (Metric.closedBall z ρ) :=
    ((continuous_const.sub (continuous_id.dist continuous_const)).pow _).continuousOn.mul
      hd.continuousOn.norm
  obtain ⟨w,hw,hm⟩ := (isCompact_closedBall z ρ).exists_isMaxOn ⟨z,h₀⟩ hc
  have hz : ρ^(n+1)*‖F z‖ ≤ P w := by simpa [P] using (show P z ≤ P w from hm h₀)
  have hp : 0 < shrink n := by linarith [shrink_ge n]
  refine hz.trans ?_
  rcases (Metric.mem_closedBall.mp hw).eq_or_lt with he|hlt
  · simp only [P,he,sub_self,zero_pow (Nat.succ_ne_zero _),zero_mul]
    positivity
  let r := (ρ-dist w z)/shrink n
  have hr : 0 < r := div_pos (sub_pos.mpr hlt) hp
  have hr' : r ≤ ρ := (div_le_self (sub_nonneg.mpr hlt.le) (by linarith [shrink_ge n] :
    1 ≤ shrink n)).trans (sub_le_self _ dist_nonneg)
  have h := average_error hr (F := F) (z := w) (fun _ hy => at_peak hlt hd (fun _ hu => hm hu) hy)
  have h₁ := hb _ hw r hr hr'
  change (ρ-dist w z)^(n+1)*‖F w‖ ≤ _
  rw [show ρ-dist w z = shrink n * r from (mul_div_cancel₀ _ hp.ne').symm,mul_pow]
  calc
    _ ≤ (shrink n^(n+1)*r^(n+1))*(2*‖average (smoothTests n hr) F w‖) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = 2*shrink n^(n+1)*(r^(n+1)*‖average (smoothTests n hr) F w‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by positivity)

end
end ConformalQFT.Spacetime.Wick
