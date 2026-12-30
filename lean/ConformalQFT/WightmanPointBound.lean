import ConformalQFT.WightmanMargin

/-! Polynomial estimates uniform in the radius of the point
approximation. Only the scale dimension bound Δ ≤ 1 is used here. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
namespace ConformalQFT.Spacetime.Wick
open Spectral
noncomputable section
set_option maxHeartbeats 1450000
variable {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : Word → H}
    {n k : ℕ} {r R : ℝ} {z w : Points n}

def degree (n : ℕ) := loss n + (n+1)
def pointConst (ν : Law) (n : ℕ) :=
  2 * shrink n^(n+1) * growthConst n (smoothMoment ν) * 10^loss n

lemma pointConst_pos (ν : Law) (n : ℕ) : 0 < pointConst ν n := by
  have h := growth_pos (smoothMoment_pos ν) n
  have h' : 0 < shrink n := by linarith [shrink_ge n]
  unfold pointConst
  positivity

lemma step_small (hR : 1 ≤ R) : ∀ᶠ k in atTop, stepSize k ≤ 1/R :=
  (step_tendsto.mono_right nhdsWithin_le_nhds).eventually
    (ge_mem_nhds (one_div_pos.mpr (zero_lt_one.trans_le hR)))

lemma window_subset (hR : 1 ≤ R) (hk : stepSize k ≤ 1/R) :
    window n R ⊆ buffer n (stepSize k) :=
  fun _ hz => buffer_mono (hk.trans (div_le_div_of_nonneg_right (by norm_num)
    (zero_le_one.trans hR))) hz.1

variable (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν) (hv : RealizesWords ν V)
include hi hc he hv

lemma approxPoint_analytic (n k : ℕ) :
    AnalyticOnNhd ℂ (approxPoint V k) (buffer n (stepSize k)) :=
  insertions_analytic hi hc he hv (step_pos k) one_pos (delta_local n k)

lemma approx_average (hd : Δ ≤ 1) (hR : 1 ≤ R) (hz : z ∈ window n R)
    (hw : dist w z ≤ 1/R) (hk : stepSize k ≤ 1/R) (hr : 0 < r) (hr' : r ≤ 1/R) :
    r^(n+1) * ‖average (smoothTests n hr) (approxPoint V k) w‖ ≤
      growthConst n (smoothMoment ν) * (10*R)^loss n := by
  have hp := zero_lt_one.trans_le hR
  have hb : w ∈ buffer n (r+stepSize k) :=
    buffer_mono (by linarith [show 5/R = 5*(1/R) by ring]) (window_ball hz hw)
  unfold approxPoint
  rw [average_swap hi hc he hv hr (show 0 < (r^Δ)⁻¹ by positivity)
    (smooth_local _ hr) (step_pos k) one_pos (delta_local n k) hb]
  have h : ‖average (delta n k) (insertions V r (r^Δ)⁻¹ (smoothTests n hr)) w‖ ≤
      productBound n (smoothMoment ν) (r^Δ)⁻¹ (10*R) := by
    refine average_bound (step_pos k).le (delta_local n k) (delta_pos n k) (delta_mass n k)
      (fun a ha => insertions_bound hi hc he hv hr (by positivity) (smooth_local n hr)
        (smoothMoment_pos ν) (smooth_exp hi n hr) (by linarith) ?_)
    exact window_gaps hR hz hw (fun i => (ha i).trans hk) hr.le hr'
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  have h₁ := hr'.trans (div_le_self zero_le_one hR)
  have h₂ : r * (r^Δ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_one (by positivity)]
    exact Real.self_le_rpow_of_le_one hr.le h₁ hd
  have h₃ := growth_pos (smoothMoment_pos ν) n
  unfold productBound
  rw [show r^(n+1)*(growthConst n (smoothMoment ν)*((r^Δ)⁻¹)^n*(10*R)^loss n) =
      (r*(r*(r^Δ)⁻¹)^n)*(growthConst n (smoothMoment ν)*(10*R)^loss n) by ring]
  exact mul_le_of_le_one_left (by positivity) (mul_le_one₀ h₁ (by positivity)
    (pow_le_one₀ (by positivity) h₂))

lemma approx_bound (hd : Δ ≤ 1) (hR : 1 ≤ R) (hk : stepSize k ≤ 1/R)
    (hz : z ∈ window n R) :
    ‖approxPoint V k z‖ ≤ pointConst ν n * R^degree n := by
  have hp := zero_lt_one.trans_le hR
  have h₃ := growth_pos (smoothMoment_pos ν) n
  have h : AnalyticOnNhd ℂ (approxPoint V k) (Metric.closedBall z (1/R)) :=
    fun _ hw => approxPoint_analytic hi hc he hv n k _ (buffer_mono (hk.trans
      (div_le_div_of_nonneg_right (by norm_num) hp.le)) (window_ball hz (Metric.mem_closedBall.mp hw)))
  have hb := peak_bound (C := growthConst n (smoothMoment ν) * (10*R)^loss n)
    (by positivity) (by positivity) h (fun _ hw _ hr hr' =>
      approx_average hi hc he hv hd hR hz (Metric.mem_closedBall.mp hw) hk hr hr')
  rw [one_div,inv_pow,inv_mul_le_iff₀ (by positivity)] at hb
  refine hb.trans_eq ?_
  unfold pointConst degree
  rw [mul_pow,pow_add]
  ring

end
end ConformalQFT.Spacetime.Wick
