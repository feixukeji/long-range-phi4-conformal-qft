import ConformalPhi4.Limit.WindowGrowth

/-! 固定红外深度时的窗外估计。协方差的一个导数有固定支集，
故只需要在对角线的固定邻域上控制连通的二点项。 -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff
open Ward1 (DD KK)

def tubeWeight (s : ℝ) (p : E3 × E3) :=
  if ‖p.1-p.2‖ ≤ s⁻¹ then growth2 p.1 + growth2 p.2 else 0

lemma tubeWeight_nn (s : ℝ) (p : E3 × E3) : 0 ≤ tubeWeight s p := by
  unfold tubeWeight; split
  · exact add_nonneg (growth2_nn _) (growth2_nn _)
  exact le_rfl

structure Tails (r : ResponseFields) (s : ℝ) : Prop where
  act : Integrable (fun x => growth2 x * r.N x)
  diag : Integrable (fun x => growth2 x * r.H x)
  pair : Integrable (fun z => tubeWeight s z * r.Q z)

variable {a s Δ Λ : ℝ} {D : DCutoff}
  (hd : 1 ≤ 2*Δ) (hs : 0 < s) (ht : s ≤ 1) (α : ℝ) (b : R3)

include ht in
lemma shell_cs (D : DCutoff) : Cs (D.shellIntegral hd hs.le) := by
  refine HasCompactSupport.intro (isCompact_closedBall 0 s⁻¹) fun x hx => ?_
  rw [Metric.mem_closedBall,dist_zero_right,not_le] at hx
  rw [D.shell_value hd hs.le ht]
  apply D.P_support _ _ hs.le ht
  rw [← inv_mul_le_iff₀ hs,mul_one]
  exact hx.le.trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    fun i => PiLp.norm_apply_le (euclid x) i)

lemma half_growth {F : Sm} (hf : Cs F) (Δ α : ℝ) (b : R3) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a : ℝ, 1 ≤ a → ∀ ha : 0 < a, ∀ x y,
      |(KK (truncated ha α b) (fun z => Δ * sigma ha α b z) F x : E3 → ℝ) y| ≤ B * growth2 x := by
  obtain ⟨C,hC,h⟩ := sigma_bound α b
  obtain ⟨B,hB,hb⟩ := CD.ex_sup hf
  choose U hU hu using fun ν => CD.ex_sup (pd_cpt hf ν)
  have hp := polyCost_nn α b
  refine ⟨(∑ ν, polyCost α b * U ν) + |Δ| * C * B,
    add_nonneg (sum_nonneg fun _ _ => mul_nonneg hp (hU _)) (by positivity),?_⟩
  intro a ha ha' x y
  rw [Ward1.KK_apply,add_mul,sum_mul]
  refine (abs_add_le ..).trans (add_le_add ((abs_sum_le_sum_abs ..).trans ?_) ?_)
  · refine sum_le_sum fun ν _ => ?_
    rw [abs_mul,mul_right_comm (polyCost α b)]
    exact mul_le_mul (trunc_bound ..) (hu ..) (abs_nonneg _) (mul_nonneg hp (growth2_nn _))
  rw [abs_mul,abs_mul]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (h a ha ha' x) (abs_nonneg _)) (hb _)
    (abs_nonneg _) (mul_nonneg (abs_nonneg _) (mul_nonneg hC (growth2_nn _)))).trans_eq (by ring)

include ht in
theorem kernel_growth (D : DCutoff) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a : ℝ, 1 ≤ a → ∀ ha : 0 < a, ∀ x y,
      |windowK D hd hs.le ha α b x y| ≤ B * tubeWeight s (x,y) := by
  obtain ⟨B,hB,h⟩ := half_growth (shell_cs hd hs ht D) Δ α b
  refine ⟨B,hB,fun a ha hp x y => ?_⟩
  simp only [windowK,DD,tubeWeight]
  split
  · rw [mul_add]
    exact (abs_add_le ..).trans (add_le_add (h a ha hp x y) (h a ha hp y x))
  rename_i hn
  rw [window_range hd hs ht hp α b D x y (not_le.mp hn),
    window_range hd hs ht hp α b D y x (by rw [norm_sub_rev]; exact not_le.mp hn)]
  simp

def radius (l : ℕ) := (l:ℝ)+1
lemma radius_ge (l : ℕ) : 1 ≤ radius l := le_add_of_nonneg_left (Nat.cast_nonneg _)
lemma radius_pos (l : ℕ) : 0 < radius l := zero_lt_one.trans_le (radius_ge l)
lemma radius_top : Tendsto radius atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

lemma expand_sigma (α : ℝ) (b : R3) {F : E3 → ℝ}
    (hm : Measurable F) (hi : Integrable (fun x => growth2 x * F x)) :
    Tendsto (fun l => ∫ x, sigma (radius_pos l) α b x * F x) atTop
      (𝓝 (∫ x, coeff α b (euclid x) * F x)) := by
  obtain ⟨B,hB,h⟩ := sigma_bound α b
  refine tendsto_integral_of_dominated_convergence (fun x => B * |growth2 x * F x|)
    (fun l => ((truncated_vf _ α b).σc.measurable.mul hm).aestronglyMeasurable)
    (hi.abs.const_mul _) (fun l => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (growth2_nn _),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h _ (radius_ge l) _ x) (abs_nonneg _)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [radius_top.eventually (eventually_ge_atTop (8*‖euclid x‖))] with l hl
  rw [(truncated_inside (radius_pos l) α b (x := x) (by linarith)).2]; rfl

include ht in
lemma expand_kernel (D : DCutoff) (Λ : ℝ) {Q : E3 × E3 → ℝ}
    (hm : Measurable Q) (hi : Integrable (fun p => tubeWeight s p * Q p)) :
    Tendsto (fun l => ∫ p : E3 × E3,
        windowK D hd hs.le (radius_pos l) α (Λ⁻¹ • b) p.1 p.2 * Q p) atTop
      (𝓝 (∫ p : E3 × E3, (endKernel D Δ Λ 1 (coeff α b) p.1 p.2 -
          endKernel D Δ Λ s (coeff α b) p.1 p.2) * Q p)) := by
  obtain ⟨B,hB,h⟩ := kernel_growth hd hs ht α (Λ⁻¹ • b) D
  refine tendsto_integral_of_dominated_convergence (fun p => B * |tubeWeight s p * Q p|)
    (fun l => ((window_cont hd hs (radius_pos l) α (Λ⁻¹ • b) D).measurable.mul hm).aestronglyMeasurable)
    (hi.abs.const_mul _) (fun l => ae_of_all _ fun p => ?_) (ae_of_all _ fun p => ?_)
  · rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (tubeWeight_nn _ _),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h _ (radius_ge l) _ p.1 p.2) (abs_nonneg _)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [radius_top.eventually
    (eventually_ge_atTop (8*(‖euclid p.1‖+2*s⁻¹)))] with l hl
  rw [window_source hd hs ht (radius_pos l) α b D (by linarith)]

end
end ConformalPhi4.Limit
