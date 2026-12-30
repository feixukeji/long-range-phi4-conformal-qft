import ConformalQFT.MeshShift
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! Derivatives of the mesh source shift and convergence of its quadratic
pairing with the source. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ConformalPhi4 Shell Filter Topology
open scoped Real FourierTransform SchwartzMap ContDiff

open private prefix_outside from ConformalQFT.MeshShift

private lemma point_mem_cube {H : ℕ} (hH : 0 < H) {z : Site}
    (hz : point H z ∈ Metric.closedBall (0:R3) 1) : z ∈ cube H := by
  have hp : 0 < (H:ℝ) := by exact_mod_cast hH
  rw [mem_closedBall_zero_iff, point, norm_smul_of_nonneg (by positivity),
    inv_mul_le_iff₀ hp, mul_one] at hz
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr (abs_le.mp ?_)
  have hi : |(z i : ℝ)| ≤ (H:ℝ) := (PiLp.norm_apply_le (embed z) i).trans hz
  exact_mod_cast hi

/-- Evaluate the last slot first, leaving a scalar function to which the
induction hypothesis can be applied. -/
private lemma next_direction {n : ℕ} (a : Fin (n+1) → R3) {f g : R3 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ∀ x, fderiv ℝ f x (a (Fin.last n)) = g x) (x : R3) :
    iteratedFDeriv ℝ (n+1) f x a = iteratedFDeriv ℝ n g x (Fin.init a) := by
  have hd := contDiff_infty.mp (hf.fderiv_right (m := ∞) (by simp)) n
  rw [← funext hg, iteratedFDeriv_succ_apply_right,
    iteratedFDeriv_clm_apply_const_apply hd le_rfl]

private lemma discrete_direction (E : Finset Site) (w : Site → ℝ) (y : Site → R3)
    {f : R3 → ℝ} (hc : ContDiff ℝ ∞ f) (x v : R3) :
    fderiv ℝ (fun t => ∑ z ∈ E, w z * f (t - y z)) x v =
      ∑ z ∈ E, w z * fderiv ℝ f (x - y z) v := by
  have hd (z : Site) : HasFDerivAt (fun t => f (t - y z)) (fderiv ℝ f (x - y z)) x := by
    simpa using! ((hc.differentiable (by simp)) (x - y z)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub (hasFDerivAt_const (y z) x))
  have h := HasFDerivAt.fun_sum (u := E) (fun z _ => (hd z).const_mul (w z))
  rw [h.fderiv, sum_apply]
  rfl

private lemma integral_direction {P f : R3 → ℝ} (hi : Integrable P)
    (hc : ContDiff ℝ ∞ f) (hf : HasCompactSupport f) (x v : R3) :
    fderiv ℝ (fun t => ∫ y, P y * f (t-y)) x v =
      ∫ y, P y * fderiv ℝ f (x-y) v := by
  let M := ContinuousLinearMap.mul ℝ ℝ
  have hd := hf.hasFDerivAt_convolution_right M hi.locallyIntegrable (hc.of_le (by simp)) x
  exact (congrArg (fun T : R3 →L[ℝ] ℝ => T v) hd.fderiv).trans
    (convolution_precompR_apply M hi.locallyIntegrable (hf.fderiv ℝ)
      (hc.continuous_fderiv (by simp)) x v)

variable {F : 𝓢(ℝ,ℝ)} {B : 𝓢(R4,ℝ)} {u : 𝓢(R3,ℝ)} {s : ℝ} {L : ℕ}
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    (hu : ∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (profile F s ‖p‖ : ℂ))
    (hz : ∀ x, 1/128 ≤ ‖x‖ → u x = 0)
    (hs : s ∈ Ioc (3/4:ℝ) (4/5)) (hL : 1 < L)

include hB hF hn hs hL in
private lemma shift_sum (k : ℕ) (f : R3 → ℝ) :
    shift F s L k f = fun x => ∑ z ∈ cube (L^k),
      (prefixCov F s L k z / ((L^k:ℕ):ℝ)^3) * f (x - point (L^k) z) := by
  funext x
  rw [shift, tsum_eq_sum (s := cube (L^k)), Finset.sum_div]
  · exact Finset.sum_congr rfl fun z _ => (div_mul_eq_mul_div ..).symm
  · intro z h
    have hp : 0 < L^k := pow_pos (zero_lt_one.trans hL) _
    rw [prefix_outside hB hF hn hs hL k z (fun hz => h (point_mem_cube hp hz)), zero_mul]

include hB hF hn hu hz hs hL in
private lemma prefix_integrable : Integrable (prefixLimit F u s) := by
  simpa only [mul_one] using
    (prefix_weak hB hF hn hu hz hs hL (continuous_const (y := (1:ℝ)))).1

include hB hF hn hu hz hs hL in
theorem shift_derivatives {f : R3 → ℝ} (hc : ContDiff ℝ ∞ f) (hf : HasCompactSupport f) (n : ℕ) (a : Fin n → R3) :
    TendstoUniformly (fun k x => iteratedFDeriv ℝ n (shift F s L k f) x a)
      (fun x => iteratedFDeriv ℝ n (fun t => ∫ y, prefixLimit F u s y * f (t-y)) x a) atTop := by
  induction n generalizing f with
  | zero =>
    simpa only [iteratedFDeriv_zero_apply] using shift_limit hB hF hn hu hz hs hL hc.continuous hf
  | succ n ih =>
    let v := a (Fin.last n)
    let g (x : R3) := fderiv ℝ f x v
    have hg : ContDiff ℝ ∞ g := (hc.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hi := prefix_integrable hB hF hn hu hz hs hL
    have hmesh (k : ℕ) (x : R3) : iteratedFDeriv ℝ (n+1) (shift F s L k f) x a =
        iteratedFDeriv ℝ n (shift F s L k g) x (Fin.init a) := by
      rw [shift_sum hB hF hn hs hL k f, shift_sum hB hF hn hs hL k g]
      refine next_direction a ?_ (fun t => discrete_direction _ _ _ hc t v) x
      exact ContDiff.sum fun _ _ =>
        contDiff_const.mul (hc.comp (contDiff_id.sub contDiff_const))
    have hlim (x : R3) :
        iteratedFDeriv ℝ (n+1) (fun t => ∫ y, prefixLimit F u s y * f (t-y)) x a =
          iteratedFDeriv ℝ n (fun t => ∫ y, prefixLimit F u s y * g (t-y)) x (Fin.init a) :=
      next_direction a (hf.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
        hi.locallyIntegrable hc) (fun t => integral_direction hi hc hf t v) x
    simp_rw [hmesh, hlim]
    exact ih hg (hf.fderiv_apply (𝕜 := ℝ) v) (Fin.init a)

include hB hF hn hu hz hs hL in
theorem shift_variance {f : R3 → ℝ} (hc : Continuous f) (hf : HasCompactSupport f) :
    Tendsto (fun k : ℕ => (∑' z, f (point (L^k) z) * shift F s L k f (point (L^k) z)) / ((L^k:ℕ):ℝ)^3)
      atTop (𝓝 (∫ x, f x * ∫ y, prefixLimit F u s y * f (x-y))) := by
  let V (x : R3) := ∫ y, prefixLimit F u s y * f (x-y)
  have hi := prefix_integrable hB hF hn hu hz hs hL
  have hV : Continuous V := hf.continuous_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    hi.locallyIntegrable hc
  have ht := shift_limit hB hF hn hu hz hs hL hc hf
  refine moving_riemann (H := fun k => L^k) (tendsto_pow_atTop_atTop_of_one_lt hL)
    (hc.mul hV) hf.mul_right (fun k z => f (point (L^k) z) * shift F s L k f (point (L^k) z))
    (K := tsupport f) hf ?_ ?_
  · intro k z h
    rw [image_eq_zero_of_notMem_tsupport h, zero_mul]
  · intro k hk z x hx
    have ht' : TendstoUniformly (fun i => shift F s L (k i) f) V atTop :=
      fun d hd => hk.eventually (ht d hd)
    exact ((hc.tendsto x).comp hx).mul (ht'.tendsto_comp hV.continuousAt hx)

end ConformalQFT.Lattice.Mesh
