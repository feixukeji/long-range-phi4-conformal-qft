import ConformalPhi4.Limit.LaplaceTaylor

open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Abstract (lap HasExp scale)

def LapBound (v : Law) := ∀ R M : ℝ, 0 ≤ M →
  ∃ B : ℝ, ∀ f : Test, BoundedTest R M f → 1 ≤ lap v f ∧ lap v f ≤ B

variable {v : Law} [IsProbabilityMeasure v] {f : Test} {t Δ : ℝ}

theorem lap_scale_error (hv : HasExp v) (hb : LapBound v) (hf : HasCompactSupport f)
    (Δ t : ℝ) :
    ∃ C : ℝ, ∀ᶠ h in 𝓝[≠] (0:ℝ),
      |lap v (scale Δ (t+h) f) - lap v (scale Δ t f) -
        h * mixedMoment v (scale Δ t f) (scale Δ t (tangent Δ f))| ≤ C*h^2 := by
  let K := Metric.closedBall t 1
  have ht : t ∈ K := Metric.mem_closedBall_self zero_le_one
  obtain ⟨R,M,hM,hb'⟩ := (scaleLines_tests Δ hf (isCompact_closedBall t 1)).bounds
  obtain ⟨B,hB⟩ := hb R M hM.le
  obtain ⟨B',hB'⟩ := hb R (M+1) (by positivity)
  obtain ⟨D,hD,hE⟩ := scale_error Δ t hf
  refine ⟨D*B'+(B+B),?_⟩
  have hl : Tendsto (fun h : ℝ => D*h^2) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((show Continuous (fun h : ℝ => D*h^2) by fun_prop).continuousWithinAt
      (x := 0) (s := {0}ᶜ)).tendsto
  have hu : ∀ᶠ h in 𝓝[≠] (0:ℝ), |h| ≤ 1 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℝ) one_pos)]
      with h hh using (by simpa [Metric.mem_ball,Real.dist_eq] using (Metric.mem_ball.mp hh).le)
  filter_upwards [hu,hl.eventually_le_const zero_lt_one,self_mem_nhdsWithin] with h hh he hn
  have hp : 0 < D*h^2 := mul_pos hD (sq_pos_of_ne_zero (show h ≠ 0 from hn))
  have ht' : t+h ∈ K := Metric.mem_closedBall.mpr (by rw [Real.dist_eq,add_sub_cancel_left]; exact hh)
  have hu' := (hb' _ (scaleLines_base Δ f ht')).1
  have hk (c : ℝ) (hc : |c| ≤ 3) := (hb' _ (scaleLines_mem Δ f ht hc)).1
  have hk' := hk h (hh.trans (by norm_num))
  have hx (g) (hg : BoundedTest R (M+1) g) := (hB' g hg).2
  have h₁ := lap_near hv hx hu' hk' hp he (hE h hh)
  have h₂ := lap_near hv hx hk' hu' hp he (hE h hh).symm
  have h₃ := lap_error hv (scale_cs Δ t hf) (scale_cs Δ t (direction_compact Δ 1 0 hf))
    (fun c hc => (hB _ (hk c hc)).2) hh
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,(abs_le.mp h₃).1,(abs_le.mp h₃).2]

theorem lap_scale_deriv (hv : HasExp v) (hb : LapBound v) (hf : HasCompactSupport f)
    (Δ t : ℝ) :
    HasDerivAt (fun s => lap v (scale Δ s f))
      (mixedMoment v (scale Δ t f) (scale Δ t (tangent Δ f))) t := by
  obtain ⟨C,hC⟩ := lap_scale_error hv hb hf Δ t
  rw [hasDerivAt_iff_tendsto_slope_zero,tendsto_iff_norm_sub_tendsto_zero]
  have hl : Tendsto (fun h : ℝ => C*|h|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((show Continuous (fun h : ℝ => C*|h|) by fun_prop).continuousWithinAt
      (x := 0) (s := {0}ᶜ)).tendsto
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hl
  filter_upwards [hC,self_mem_nhdsWithin] with h hh hn
  have hn' : h ≠ 0 := hn
  rw [smul_eq_mul,Real.norm_eq_abs,show ∀ a b : ℝ,
    h⁻¹*a-b = h⁻¹*(a-h*b) from fun _ _ => by field_simp,abs_mul,abs_inv,
    inv_mul_le_iff₀ (abs_pos.mpr hn')]
  refine hh.trans_eq ?_
  rw [mul_left_comm,← sq,sq_abs]

theorem response_deriv (hv : HasExp v) (hb : LapBound v) (hf : HasCompactSupport f)
    (Δ t : ℝ) :
    HasDerivAt (fun s => Real.log (lap v (scale Δ s f)))
      (response v (scale Δ t f) (tangent Δ (scale Δ t f))) t := by
  rw [response,tangent_scale Δ t hf]
  exact (lap_scale_deriv hv hb hf Δ t).log (integral_exp_pos (hv _ (scale_cs _ _ hf))).ne'

end
end ConformalPhi4.Limit
