import ConformalPhi4.Limit.Vector
import ConformalPhi4.WardConf

/-! §6.1 内球上的两个端点。将径向微分改为上下限微分，
再用有限作用距离局部去掉协方差的非零镜像。 -/
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff
open Ward1 (dot eul DD)

variable (D : DCutoff) {Δ s a : ℝ} (hd : 1 ≤ 2*Δ) (hs : 0 ≤ s) (ht : s ≤ 1)

lemma dot_inner (x y : E3) : dot x y = ⟪euclid x, euclid y⟫ := by
  simp [dot,PiLp.inner_apply,mul_comm]

lemma dot_norm (x : E3) : dot x x = ‖euclid x‖^2 := by
  rw [dot_inner,real_inner_self_eq_norm_sq]

include ht in
theorem P_radial : Ward1.Radial (D.shellIntegral hd hs) := by
  intro x y h
  rw [D.shell_value hd hs ht,D.shell_value hd hs ht]
  rw [dot_norm,dot_norm] at h
  have he := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  exact (D.P_invariant Δ s 1 (refl (euclid x - euclid y)) (euclid x)).symm.trans
    (congrArg (D.P Δ s 1) (Submodule.reflection_sub he))

include ht in
theorem euler_shell (x : E3) :
    eul Δ (D.shellIntegral hd hs) x = D.u (euclid x) - s^(2*Δ) * D.u (s • euclid x) := by
  let F := D.shellIntegral hd hs
  let z := euclid x
  let U := fun t => D.P Δ 0 t z
  have hc := Cov141.cont_int hd D.u_cont z
  have hU (t : ℝ) : HasDerivAt U (t^(2*Δ-1) * D.u (t • z)) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hp : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).smul_const x
  have hx : HasDerivAt (fun t : ℝ => (F : E3 → ℝ) (t • x)) (fderiv ℝ (F : E3 → ℝ) x x) 1 := by
    have hh := ((sm_diff F _).hasFDerivAt.comp_hasDerivAt _ hp)
    rw [one_smul] at hh
    exact hh
  have he : (fun t : ℝ => t^(2*Δ) * (F : E3 → ℝ) (t • x)) =ᶠ[𝓝 1]
      fun t => U t - U (s*t) := by
    filter_upwards [lt_mem_nhds zero_lt_one] with t ht'
    have ht0 : 0 < t := ht'
    have h := Cov141.PU_scale (p := 2*Δ) (u := D.u) (inv_pos.mpr ht0) hs ht z
    rw [Real.inv_rpow ht0.le,Real.rpow_neg ht0.le,inv_inv,inv_inv,div_inv_eq_mul,
      div_inv_eq_mul,one_mul] at h
    unfold F U
    rw [D.shell_value hd hs ht,map_smul,h,DCutoff.P,DCutoff.P,
      ← Cov141.PU_add hd D.u_cont 0 (s*t) t,add_sub_cancel_left]
  have h₁ := ((hasDerivAt_id' (1:ℝ)).rpow_const (p := 2*Δ) (Or.inl one_ne_zero)).mul hx
  have h₂ := (hU 1).sub ((hU (s*1)).comp 1 ((hasDerivAt_id' (1:ℝ)).const_mul s))
  have eq := h₁.unique (h₂.congr_of_eventuallyEq he)
  have hpw : s^(2*Δ-1) * s = s^(2*Δ) := by
    rcases hs.eq_or_lt with h|h
    · rw [← h,mul_zero,Real.zero_rpow (by linarith : 2*Δ ≠ 0)]
    rw [← Real.rpow_add_one h.ne',sub_add_cancel]
  simp only [one_smul,Real.one_rpow,one_mul,mul_one] at eq
  unfold eul
  rw [← Ward1.dir_eq]
  change 2*Δ*(F : E3 → ℝ) x + fderiv ℝ (F : E3 → ℝ) x x =
    D.u z - s^(2*Δ)*D.u (s • z)
  rw [← hpw]
  linarith only [eq]

theorem wick_diagonal (hd : 1 ≤ 2*Δ) :
    2*Δ * D.P Δ 0 1 0 = D.u 0 := by
  have h := euler_shell D hd (s := 0) le_rfl zero_le_one 0
  rw [eul,← Ward1.dir_eq,map_zero,add_zero,D.shell_value hd le_rfl zero_le_one,
    map_zero,Real.zero_rpow (by linarith : 2*Δ ≠ 0),zero_mul,sub_zero] at h
  exact h

lemma conformal_dot (α : ℝ) (b : R3) (x y : E3) :
    ∑ ν, (gen α b ν x - gen α b ν y) * (x ν - y ν) =
      ((α+2*⟪b,euclid x⟫) + (α+2*⟪b,euclid y⟫))/2 * dot (x-y) (x-y) := by
  have hs := Ward1.conf_sct (WithLp.ofLp b) x y
  have hd := Ward1.conf_dil x y
  simp only [gen,← dot_norm,show ∀ z, ⟪b,euclid z⟫ = dot (WithLp.ofLp b) z from
    fun z => (dot_inner _ _).symm,Fin.sum_univ_three]
  simp only [Fin.sum_univ_three] at hs hd
  linear_combination hs + α * hd

variable (ha : 0 < a) {C : Sm}
  (hC : ∀ z, (C : E3 → ℝ) z = ∑' k : DCutoff.Grid, D.P Δ s 1 (euclid z + shift a k))
  (hr : 1 ≤ s * (a/2))

include ha hC hr hd hs ht in
lemma chart_cov {z : E3} (hz : ‖euclid z‖ < a/2) :
    (C : E3 → ℝ) =ᶠ[𝓝 z] (D.shellIntegral hd hs : E3 → ℝ) := by
  filter_upwards [(euclid.continuous.norm.tendsto z).eventually (gt_mem_nhds hz)] with w hw
  rw [hC,tsum_eq_single (0 : DCutoff.Grid),D.shell_value hd hs ht]
  · have h0 : shift a 0 = 0 := by ext i; simp [shift]
    rw [h0,add_zero]; rfl
  intro k hk
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hk
  have hi' : 1 ≤ |(k i : ℝ)| := by
    change k i ≠ 0 at hi
    exact_mod_cast (show (1:ℤ) ≤ |k i| from by have := abs_pos.mpr hi; omega)
  have hb : a ≤ ‖shift a k‖ := by
    have hu : |a * (k i : ℝ)| ≤ ‖shift a k‖ := PiLp.norm_apply_le (shift a k) i
    rw [abs_mul,abs_of_pos ha] at hu
    exact (le_mul_of_one_le_right ha.le hi').trans hu
  apply D.P_support _ _ hs ht
  refine hr.trans (mul_le_mul_of_nonneg_left ?_ hs)
  have hu := norm_sub_le (euclid w + shift a k) (euclid w)
  rw [add_sub_cancel_left] at hu
  change ‖euclid w‖ < a/2 at hw
  linarith

include hC hr hd hs ht in
theorem chart_endpoints (α : ℝ) (b : R3) {x y : E3}
    (hx : ‖euclid x‖ ≤ a/8) (hy : ‖euclid y‖ ≤ a/8) :
    DD (truncated ha α b) (fun z => Δ * sigma ha α b z) C x y =
      ((α+2*⟪b,euclid x⟫) + (α+2*⟪b,euclid y⟫))/2 *
        (D.u (euclid (x-y)) - s^(2*Δ) * D.u (s • euclid (x-y))) := by
  have hxy : ‖euclid (x-y)‖ < a/2 := by rw [map_sub]; linarith [norm_sub_le (euclid x) (euclid y)]
  have hyx : ‖euclid (y-x)‖ < a/2 := by rw [← neg_sub,map_neg,norm_neg]; exact hxy
  have e z (hz : ‖euclid z‖ < a/2) := chart_cov D hd hs ht ha hC hr hz
  have ep z (hz : ‖euclid z‖ < a/2) ν : (pd ν C : E3 → ℝ) z =
      (pd ν (D.shellIntegral hd hs) : E3 → ℝ) z := by
    rw [pd_apply,pd_apply,(e z hz).fderiv_eq]
  have he : DD (truncated ha α b) (fun z => Δ * sigma ha α b z) C x y =
      DD (truncated ha α b) (fun z => Δ * sigma ha α b z) (D.shellIntegral hd hs) x y := by
    simp only [DD,Ward1.KK_apply,(e _ hxy).eq_of_nhds,(e _ hyx).eq_of_nhds,ep _ hxy,ep _ hyx]
  obtain ⟨ex,sx⟩ := truncated_inside ha α b hx
  obtain ⟨ey,sy⟩ := truncated_inside ha α b hy
  rw [he,Ward1.DD_conf (P_radial D hd hs ht) ?_,sx,sy,euler_shell D hd hs ht]
  simp only [ex,ey,sx,sy]
  exact conformal_dot α b x y

end
end ConformalPhi4.Limit
