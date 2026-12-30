import ConformalPhi4.TheoremDKernel
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! A smooth Gaussian realization for noncompact Hilbert kernels.
All localizations use the same Gaussian sequence and the same Parseval frame. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ContDiff InnerProductSpace
namespace ConformalPhi4.Flow.FC
noncomputable section
open Reveal

namespace White
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def cut (n : ℕ) : ContDiffBump (0:E3) :=
  ⟨n+1,n+2,by positivity,by linarith⟩

variable (G : GF H) {k : E3 → H} (hk : ContDiff ℝ ∞ k)

def trunc (G : GF H) {k : E3 → H} (hk : ContDiff ℝ ∞ k) (n : ℕ) : GF H :=
  ⟨G.b,G.par,⟨fun x => cut n x • k x,(cut n).contDiff.smul hk,(cut n).hasCompactSupport.smul_right⟩⟩

def diff (G : GF H) {k : E3 → H} (hk : ContDiff ℝ ∞ k) (n : ℕ) : GF H :=
  let A := (trunc G hk (n+1)).K
  let B := (trunc G hk n).K
  ⟨G.b,G.par,⟨fun x => A.k x - B.k x,A.smo.sub B.smo,A.cpt.sub B.cpt⟩⟩

lemma trunc_eq {n : ℕ} {x : E3} (hx : ‖x‖ ≤ (n:ℝ)+1) : (trunc G hk n).K.k x = k x := by
  have hm : x ∈ Metric.closedBall (0:E3) (cut n).rIn := by
    rw [Metric.mem_closedBall,dist_zero_right]; exact hx
  change cut n x • k x = _
  rw [(cut n).one_of_mem_closedBall hm,one_smul]

def series (G : GF H) {k : E3 → H} (hk : ContDiff ℝ ∞ k) (ξ : Xc) (x : E3) : ℝ :=
  ((trunc G hk 0).I ξ : E3 → ℝ) x + ∑' n, ((diff G hk n).I ξ : E3 → ℝ) x

lemma series_eq (ξ : Xc) {n : ℕ} {x : E3} (hx : ‖x‖ ≤ (n:ℝ)+1) :
    series G hk ξ x = ((trunc G hk 0).I ξ : E3 → ℝ) x +
      ∑ j ∈ range n, ((diff G hk j).I ξ : E3 → ℝ) x := by
  unfold series
  congr 1
  refine tsum_eq_sum fun j hj => (diff G hk j).I_supp ?_
  have hnj : (n:ℝ) ≤ j := by exact_mod_cast (not_lt.mp (mt mem_range.mpr hj))
  change (trunc G hk (j+1)).K.k x - (trunc G hk j).K.k x = 0
  rw [trunc_eq G hk (by push_cast; linarith),trunc_eq G hk (by linarith),sub_self]

def path (G : GF H) {k : E3 → H} (hk : ContDiff ℝ ∞ k) (ξ : Xc) : Sm :=
  ⟨series G hk ξ, by
    change ContDiff ℝ ∞ (series G hk ξ)
    rw [contDiff_iff_contDiffAt]
    intro x
    obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
    have h : ContDiff ℝ ∞ (fun y => ((trunc G hk 0).I ξ : E3 → ℝ) y +
        ∑ j ∈ range n, ((diff G hk j).I ξ : E3 → ℝ) y) :=
      (sm _).add (ContDiff.sum fun _ _ => sm _)
    refine h.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hn)] with y hy
    exact series_eq G hk ξ (le_trans (le_of_lt hy) (le_add_of_nonneg_right zero_le_one))⟩

theorem path_meas : Measurable (path G hk) := by
  apply meas_iff.mpr
  intro x
  obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
  have he (ξ : Xc) := series_eq G hk ξ (n := n) (x := x) (by linarith)
  change Measurable fun ξ => series G hk ξ x
  simp only [he]
  exact ((ev_meas_at x).comp (trunc G hk 0).I_meas).add
    (measurable_sum _ fun j _ => (ev_meas_at x).comp (diff G hk j).I_meas)

variable [CompleteSpace H]

lemma path_trunc {n : ℕ} {x : E3} (hx : ‖x‖ ≤ (n:ℝ)+1) :
    ∀ᵐ ξ ∂stdγ ℕ, (path G hk ξ : E3 → ℝ) x = ((trunc G hk n).I ξ : E3 → ℝ) x := by
  let v := fun m => (trunc G hk m).K.k x
  have he (m) : ∀ᵐ ξ ∂stdγ ℕ, ((diff G hk m).I ξ : E3 → ℝ) x =
      ((trunc G hk (m+1)).I ξ : E3 → ℝ) x - ((trunc G hk m).I ξ : E3 → ℝ) x := by
    filter_upwards [(diff G hk m).pw_Li [] x, (trunc G hk (m+1)).pw_Li [] x,
      (trunc G hk m).pw_Li [] x, G.Li_sub (v (m+1)) (v m)] with ξ hd h' h hs
    simp only [pw_nil] at hd h' h
    rw [hd,h',h]; exact hs
  filter_upwards [ae_all_iff.mpr he] with ξ h
  change series G hk ξ x = _
  rw [series_eq G hk ξ hx]
  simp_rw [h]
  rw [sum_range_sub (fun m => ((trunc G hk m).I ξ : E3 → ℝ) x)]
  abel

lemma path_eval (x : E3) :
    (fun ξ => (path G hk ξ : E3 → ℝ) x) =ᵐ[stdγ ℕ] G.Li (k x) := by
  obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
  have hx : ‖x‖ ≤ (n:ℝ)+1 := by linarith
  filter_upwards [path_trunc G hk hx,(trunc G hk n).pw_Li [] x] with ξ h h'
  rw [pw_nil] at h'
  rw [h,h']
  change G.Li ((trunc G hk n).K.k x) ξ = _
  rw [trunc_eq G hk hx]

lemma path_gaussian : IsGaussianProcess (fun x ξ => (path G hk ξ : E3 → ℝ) x) (stdγ ℕ) := by
  refine ⟨fun I => ?_⟩
  obtain ⟨b,hb⟩ := I.finite_toSet.isCompact.exists_bound_of_continuousOn
    (continuous_id (X := E3)).continuousOn
  obtain ⟨n,hn⟩ := exists_nat_gt b
  refine ((trunc G hk n).isGaussianProcess_I.hasGaussianLaw I).congr ?_
  have hx (i : I) : ‖i.val‖ ≤ (n:ℝ)+1 := (hb i.val i.property).trans (by linarith)
  filter_upwards [ae_all_iff.mpr (fun i : I => path_trunc G hk (hx i))] with ξ h
  exact funext fun i => (h i).symm

include hk in
theorem exists_law [TopologicalSpace.SeparableSpace H] :
    ∃ μ : Measure Sm, IsProbabilityMeasure μ ∧
      IsGaussianProcess (fun (x : E3) (φ : Sm) => (φ : E3 → ℝ) x) μ ∧
      (∀ x, ∫ φ, (φ : E3 → ℝ) x ∂μ = 0) ∧
      ∀ x y, ∫ φ, (φ : E3 → ℝ) x * (φ : E3 → ℝ) y ∂μ = ⟪k x,k y⟫_ℝ := by
  obtain ⟨b,hb⟩ := ex_frame H
  let A : GF H := ⟨b,hb,⟨fun _ => 0,contDiff_const,HasCompactSupport.zero⟩⟩
  have hm := path_meas A hk
  refine ⟨(stdγ ℕ).map (path A hk),Measure.isProbabilityMeasure_map hm.aemeasurable,
    ⟨fun I => ⟨?_⟩⟩,fun x => ?_,fun x y => ?_⟩
  · have hI : Measurable fun φ : Sm => I.restrict (φ : E3 → ℝ) :=
      measurable_pi_lambda _ fun i => ev_meas_at _
    rw [Measure.map_map hI hm]
    exact ((path_gaussian A hk).hasGaussianLaw I).isGaussian_map
  · rw [integral_map hm.aemeasurable (ev_meas_at x).aestronglyMeasurable]
    exact (integral_congr_ae (path_eval A hk x)).trans (A.Li_mean _)
  · rw [integral_map (f := fun φ : Sm => (φ:E3 → ℝ) x * (φ:E3 → ℝ) y) hm.aemeasurable ((ev_meas_at x).mul (ev_meas_at y)).aestronglyMeasurable]
    exact (integral_congr_ae ((path_eval A hk x).mul (path_eval A hk y))).trans
      (A.Li_integral_mul _ _)

end White
end
end ConformalPhi4.Flow.FC
