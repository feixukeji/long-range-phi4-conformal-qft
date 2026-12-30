import ConformalPhi4.Limit.ShiftedBand

/-! 紧支末层方向的周期化。整张中心胞腔上最终完全相同，所有胞腔的
C² 方向半径由原方向统一控制。 -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Classical

variable {u : Sm} {a : ℕ} {R : ℝ}

def liftedDir (hu : CompactPath u) (q : ℕ) := Volume.wrap (q+3) hu

lemma wrap_central (hu : CompactPath u) :
    ∀ᶠ q : ℕ in atTop, ∀ x : E3, ‖x‖ < (↑(q+3:ℕ):ℝ)/2+1 →
      (liftedDir hu q : E3 → ℝ) x = (u : E3 → ℝ) x := by
  obtain ⟨B,hB⟩ := hu.isCompact.isBounded.subset_closedBall (0:E3)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (2*B+2))] with q hq
  intro x hx
  let p := ((q+3:ℕ):ℝ)
  have hp : 0 < p := by unfold p; positivity
  have hr : 2*B+2 < p := by unfold p; push_cast; linarith
  change (∑' z : DCutoff.Grid, (u : E3 → ℝ) (x+DCutoff.move p z)) = _
  rw [tsum_eq_single (0:DCutoff.Grid)]
  · rw [show DCutoff.move p 0 = 0 by ext i; change p*((0:DCutoff.Grid) i:ℝ) = 0; simp,add_zero]
  intro z hz
  by_contra hn
  have hb := Metric.mem_closedBall.mp (hB (subset_tsupport (u:E3 → ℝ) hn))
  rw [dist_zero_right] at hb
  apply hz
  have h : ‖DCutoff.move p z‖ < p := by
    have ht := norm_sub_le (x + DCutoff.move p z) x
    rw [add_sub_cancel_left] at ht
    change ‖x‖ < p/2+1 at hx
    linarith
  funext i
  have ht : |p * (z i:ℝ)| < p := (norm_le_pi_norm (DCutoff.move p z) i).trans_lt h
  rw [abs_mul,abs_of_pos hp,mul_lt_iff_lt_one_right hp] at ht
  have : |z i| < 1 := by exact_mod_cast ht
  change z i = 0; rw [abs_lt] at this; omega

lemma center_point {p : ℝ} (hp : 0 < p) (x : E3) :
    ∃ z, ‖x - DCutoff.move p z‖ ≤ p/2 := by
  let z := nearest (p⁻¹ • euclid x)
  refine ⟨z,(pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ p/2)).mpr fun i => ?_⟩
  have h : |p⁻¹ * x i - (z i:ℝ)| ≤ 1/2 := nearest_bound (p⁻¹ • euclid x) i
  have he := mul_le_mul_of_nonneg_left h hp.le
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,mul_sub,mul_inv_cancel_left₀ hp.ne'] at he
  change |x i - p * (z i:ℝ)| ≤ p/2
  linarith

lemma pa_periodic {p : ℝ} (hu : u ∈ periodicSet p) (z : DCutoff.Grid) (α : Fin 3 → ℕ)
    (x : E3) : (pa α u : E3 → ℝ) x = (pa α u : E3 → ℝ) (x-DCutoff.move p z) := by
  have he : u = shf (DCutoff.move p z) u := by
    ext y
    have h : (u : E3 → ℝ) (y-DCutoff.move p z+DCutoff.move p z) =
        (u : E3 → ℝ) (y-DCutoff.move p z) := hu (euclid (y-DCutoff.move p z)) z
    rw [sub_add_cancel] at h; exact h
  rw [pa_wd]
  conv_lhs => rw [he,pw_shf,shf_apply]

lemma wrap_direction (hu : CompactPath u) (hr : ∀ b, C2 b u ≤ R) :
    ∀ᶠ q in atTop, Volume.Direction R (univ : Finset (Site (q+3))) (liftedDir hu q) := by
  filter_upwards [wrap_central hu] with q he
  have hp : 0 < ((q+3:ℕ):ℝ) := by positivity
  have h : liftedDir hu q ∈ periodicSet ((q+3:ℕ):ℝ) := wrap_periodic hu
  refine ⟨h,fun b _ => C2_le _ ((apply_nonneg _ _).trans (hr b)) fun α hα x _ => ?_⟩
  obtain ⟨z,hz⟩ := center_point hp x
  let y := x-DCutoff.move (q+3:ℕ) z
  have ht : (pa α (liftedDir hu q-u) : E3 → ℝ) y = 0 := by
    refine pa_loc (U := {w : E3 | ‖w‖ < (↑(q+3:ℕ):ℝ)/2+1})
      (isOpen_lt continuous_norm continuous_const) α (fun w hw => ?_) y
      (hz.trans_lt (lt_add_one _))
    exact sub_eq_zero.mpr (he w hw)
  rw [map_sub] at ht
  have hv : (pa α (liftedDir hu q) : E3 → ℝ) y = (pa α u : E3 → ℝ) y :=
    sub_eq_zero.mp ht
  rw [pa_periodic h z α x,hv]
  exact (le_C2 u hα (siteOf_cube y)).trans (hr _)

lemma wrap_agree (hu : CompactPath u) (b : Volume.Grid) :
    ∀ᶠ q in atTop, C2 b (liftedDir hu q - u) = 0 := by
  obtain ⟨B,hB⟩ := (cube_compact b).isBounded.subset_closedBall (0:E3)
  filter_upwards [wrap_central hu,tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*B))]
    with q he hq
  refine le_antisymm (C2_le _ le_rfl fun α _ x hx => ?_) (apply_nonneg _ _)
  have hx' := Metric.mem_closedBall.mp (hB hx)
  rw [dist_zero_right] at hx'
  have hh : (pa α (liftedDir hu q-u) : E3 → ℝ) x = 0 := by
    refine pa_loc (U := {w : E3 | ‖w‖ < (↑(q+3:ℕ):ℝ)/2+1})
      (isOpen_lt continuous_norm continuous_const) α (fun w hw => ?_) x ?_
    · exact sub_eq_zero.mpr (he w hw)
    change ‖x‖ < _; push_cast; linarith
  rw [hh,abs_zero]

lemma wrap_restrict (hu : CompactPath u) (X : Finset Blk) (σ : ℕ) (hσ : 2 ≤ σ) :
    ∀ᶠ q in atTop, restrictSmooth σ hσ X (liftedDir hu q) = restrictSmooth σ hσ X u := by
  filter_upwards [(eventually_all_finset X).mpr (fun x _ => wrap_agree hu x.pos)] with q hq
  rw [← sub_eq_zero,← map_sub]
  exact restrict_zero hσ hq

lemma wrap_source (hu : CompactPath u) {j : E3 → ℝ} (hj : Ward1.BC j) :
    ∀ᶠ q in atTop, ∀ t : ℝ, FluctuationLaw.smearSource j (t • liftedDir hu q) =
      t * FluctuationLaw.smearSource j u := by
  obtain ⟨B,hB⟩ := hj.supp
  filter_upwards [wrap_central hu,tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*B))]
    with q he hq
  intro t
  rw [FluctuationLaw.smearSource,FluctuationLaw.smearSource,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change j x * (t * (liftedDir hu q : E3 → ℝ) x) = _
  by_cases hx : B < ‖x‖
  · simp [hB _ hx]
  rw [he x (by push_cast; linarith),mul_left_comm]

end
end ConformalPhi4.Limit
