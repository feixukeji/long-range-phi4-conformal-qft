import ConformalQFT.WightmanHermitian
import Mathlib.Analysis.Complex.Convex

/-! Uniqueness from vertical boundary estimates. Baire's theorem gives
an interval of uniform estimates. The square then extends by zero
with zero derivative through that interval. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
namespace ConformalQFT.Spacetime.Wick
open Spectral
noncomputable section
set_option maxHeartbeats 1200000

def half := {z : ℂ | 0 < z.im}
lemma half_open : IsOpen half := isOpen_lt continuous_const Complex.continuous_im
lemma half_connected : IsPreconnected half := (convex_halfSpace_im_gt 0).isPreconnected

lemma slope_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E}
    {a b : E} (hf : Tendsto f (𝓝[>] 0) (𝓝 a)) (hg : Tendsto g (𝓝[>] 0) (𝓝 b))
    (hd : ∀ t ∈ Ioc (0:ℝ) 1, HasDerivAt f (g t) t) :
    ∃ C > (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), ‖f t-a‖ ≤ C*t := by
  let C := ‖b‖+1
  have h₁ : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc (0:ℝ) 1 ∧ ‖g t‖ < C :=
    Jet.near.and (hg.norm.eventually (gt_mem_nhds (lt_add_one _)))
  obtain ⟨d,h₀,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h₁
  refine ⟨C,by unfold C; positivity,?_⟩
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc (0:ℝ) d := Ioc_mem_nhdsGT h₀
  filter_upwards [hh] with t ht
  have hlim : Tendsto (fun s => C*‖t-s‖) (𝓝[>] (0:ℝ)) (𝓝 (C*t)) := by
    simpa [abs_of_pos ht.1] using! ((continuous_const.mul
      (continuous_const.sub continuous_id).norm : Continuous (fun s => C*‖t-s‖)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hf).norm hlim ?_
  filter_upwards [hh] with s hs
  exact (convex_Ioc (0:ℝ) d).norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (hd u (h hu).1).differentiableAt)
    (fun u hu => (hd u (h hu).1).deriv.symm ▸ (h hu).2.le) hs ht

variable {F : ℂ → ℂ}

def zeroBelow (F : ℂ → ℂ) (z : ℂ) := if 0 < z.im then F z ^ 2 else 0

lemma zeroBelow_deriv {x : ℂ} (hx : x.im = 0) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᶠ z in 𝓝 x, 0 < z.im → ‖F z‖ ≤ C*z.im) :
    HasDerivAt (zeroBelow F) 0 x := by
  rw [hasDerivAt_iff_tendsto_slope]
  have ht : Tendsto (fun z => C^2 * ‖z-x‖) (𝓝[≠] x) (𝓝 0) := by
    simpa using (((continuous_id.tendsto x).sub_const x).norm.const_mul (C^2)).mono_left
      (nhdsWithin_le_nhds (s := {x}ᶜ))
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hb,self_mem_nhdsWithin] with z hz h
  have hp : 0 < ‖z-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  rw [slope_def_field,show zeroBelow F x = 0 by simp [zeroBelow,hx],sub_zero,norm_div,
    div_le_iff₀ hp]
  by_cases hi : 0 < z.im
  · have h₁ : z.im ≤ ‖z-x‖ := by simpa [hx] using Complex.im_le_norm (z-x)
    rw [zeroBelow,if_pos hi,norm_pow,mul_assoc,← sq,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hz hi).trans (mul_le_mul_of_nonneg_left h₁ hC)) _
  rw [zeroBelow,if_neg hi,norm_zero]
  positivity

private lemma bounded_interval (hd : AnalyticOnNhd ℂ F half)
    (hb : ∀ x : ℝ, ∃ C > (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), ‖F (x+height t)‖ ≤ C*t) :
    ∃ x : ℝ, ∃ C ≥ (0:ℝ), ∀ᶠ z in 𝓝 (x:ℂ), 0 < z.im → ‖F z‖ ≤ C*z.im := by
  let A (k : ℕ) := {x : ℝ | ∀ t ∈ Ioc (0:ℝ) (stepSize k), ‖F (x+height t)‖ ≤ (k:ℝ)*t}
  have hclosed (k) : IsClosed (A k) := by
    simp only [A,Set.ofPred_forall]
    refine isClosed_iInter fun t => isClosed_iInter fun ht =>
      isClosed_le (Continuous.norm (continuous_iff_continuousAt.mpr fun x => ?_)) continuous_const
    exact (hd _ (show (x:ℂ)+height t ∈ half by simpa [half] using ht.1)).continuousAt.comp
      (f := fun x : ℝ => (x:ℂ)+height t) (by fun_prop)
  have hcov : ⋃ k, A k = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨C,_,hC⟩ := hb x
    obtain ⟨d,h₀,hd⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hC
    obtain ⟨k,hk,hk'⟩ := ((step_tendsto.mono_right nhdsWithin_le_nhds).eventually
      (ge_mem_nhds h₀) |>.and (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C))).exists
    exact mem_iUnion.mpr ⟨k,fun _ ht => (hd ⟨ht.1,ht.2.trans hk⟩).trans
      (mul_le_mul_of_nonneg_right hk' ht.1.le)⟩
  obtain ⟨k,x,hx⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcov
  refine ⟨x,k,Nat.cast_nonneg _,?_⟩
  have h₁ : ∀ᶠ z in 𝓝 (x:ℂ), z.re ∈ A k :=
    (Complex.continuous_re.tendsto x).eventually (mem_interior_iff_mem_nhds.mp hx)
  filter_upwards [h₁,(Complex.continuous_im.tendsto x).eventually
    (ge_mem_nhds (show (x:ℂ).im < stepSize k from step_pos k))] with z hz hz' hi
  simpa [height] using hz z.im ⟨hi,hz'⟩

lemma edge_zero (hd : AnalyticOnNhd ℂ F half)
    (hb : ∀ x : ℝ, ∃ C > (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), ‖F (x+height t)‖ ≤ C*t) :
    EqOn F (fun _ => 0) half := by
  obtain ⟨x,C,hC,h⟩ := bounded_interval hd hb
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  let U := Metric.ball (x:ℂ) r
  have hA : AnalyticOnNhd ℂ (zeroBelow F) U := by
    refine analytic_of_diff Metric.isOpen_ball fun z hz =>
      DifferentiableAt.differentiableWithinAt ?_
    rcases lt_trichotomy 0 z.im with hi|hi|hi
    · refine ((hd z hi).differentiableAt.pow 2).congr_of_eventuallyEq ?_
      filter_upwards [half_open.mem_nhds hi] with w hw
      exact if_pos hw
    · exact (zeroBelow_deriv hi.symm hC (Filter.mem_of_superset
        (Metric.isOpen_ball.mem_nhds hz) hs)).differentiableAt
    refine (differentiableAt_const (0:ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [(Complex.continuous_im.tendsto z).eventually (gt_mem_nhds hi)] with w hw
    exact if_neg (not_lt.mpr hw.le)
  have he : EqOn (zeroBelow F) (fun _ => 0) U := by
    refine identity_real (convex_ball _ _).isPreconnected (Metric.mem_ball_self hr)
      hA analyticOnNhd_const (Eventually.of_forall fun a => ?_)
    simp [zeroBelow]
  let y := (x:ℂ)+height (r/2)
  have hy : y ∈ half := by simpa [y,half] using half_pos hr
  have hy' : y ∈ U := by
    simpa [U,y,height,dist_eq_norm,abs_of_pos hr] using half_lt_self hr
  refine hd.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const half_connected hy ?_
  filter_upwards [half_open.mem_nhds hy,Metric.isOpen_ball.mem_nhds hy'] with w hw hw'
  have h₂ : zeroBelow F w = 0 := he hw'
  rw [zeroBelow,if_pos (show 0 < w.im from hw)] at h₂
  simpa using h₂

end
end ConformalQFT.Spacetime.Wick
