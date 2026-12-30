import ConformalQFT.BridgeShiftKernel

/-! An integrable kernel acts on a compact test by convolution. The
derivatives fall on the test, so convergence of kernels in L¹ gives
uniform convergence of each directional derivative. -/
namespace ConformalQFT.Lattice.Bridge.Shift
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Mesh
open scoped SchwartzMap Real FourierTransform ContDiff
open private next_direction integral_direction from ConformalQFT.MeshVariance
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5200

def applyKernel (p f : R3 → ℝ) (x : R3) := ∫ y, p y * f (x-y)

lemma apply_eq (L : ℕ) (ε : ℝ) (n : ℕ) (C D : Sm) (f : Test) (x : R3) :
    applyKernel (kernel ε ((L:ℝ)^n) C D) f x = shiftBy L ε n C D f x := by
  let p := kernel ε ((L:ℝ)^n) C D
  rw [applyKernel,← integral_sub_left_eq_self (fun y => p y * f (x-y)) volume x]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [sub_sub_cancel,mul_comm]
  rfl

lemma outside {p f : R3 → ℝ} (hp : ∀ y, 1 < ‖y‖ → p y = 0)
    {R : ℝ} (hf : ∀ y ∈ tsupport f, ‖y‖ ≤ R) {x : R3} (hx : R+1 < ‖x‖) :
    applyKernel p f x = 0 := by
  refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
  by_cases hy : 1 < ‖y‖
  · exact mul_eq_zero_of_left (hp y hy) _
  have h : x-y ∉ tsupport f := fun h => by linarith [norm_sub_norm_le x y,hf _ h]
  exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport h)

lemma smooth {p f : R3 → ℝ} (hp : Integrable p) (hc : ContDiff ℝ ∞ f)
    (hf : HasCompactSupport f) : ContDiff ℝ ∞ (applyKernel p f) :=
  hf.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hp.locallyIntegrable hc

variable {p : ℕ → R3 → ℝ} {q f : R3 → ℝ}

lemma uniform (hp : ∀ n, Integrable (p n)) (hq : Integrable q)
    (ht : Tendsto (fun n => ∫ y, ‖q y - p n y‖) atTop (𝓝 0))
    (hc : Continuous f) (hf : HasCompactSupport f) :
    TendstoUniformly (fun n => applyKernel (p n) f) (applyKernel q f) atTop := by
  obtain ⟨M,hM⟩ := hf.exists_bound_of_continuous hc
  have hh (x : R3) {w : R3 → ℝ} (hw : Integrable w) :
      Integrable (fun y => w y * f (x-y)) :=
    hw.mul_bdd (g := fun y => f (x-y)) (by fun_prop)
      (ae_of_all _ fun y => hM _)
  have hm : Tendsto (fun n => (∫ y, ‖q y - p n y‖) * M) atTop (𝓝 0) := by
    simpa only [zero_mul] using ht.mul_const M
  refine Metric.tendstoUniformly_iff.mpr fun δ hδ => ?_
  filter_upwards [hm.eventually (gt_mem_nhds hδ)] with n hn x
  refine lt_of_le_of_lt ?_ hn
  rw [dist_eq_norm,applyKernel,applyKernel,← integral_sub (hh x hq) (hh x (hp n)),
    ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((hq.sub (hp n)).norm.mul_const M)
    (ae_of_all _ fun y => ?_)
  rw [← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)

lemma derivatives (hp : ∀ n, Integrable (p n)) (hq : Integrable q)
    (ht : Tendsto (fun n => ∫ y, ‖q y - p n y‖) atTop (𝓝 0))
    (hc : ContDiff ℝ ∞ f) (hf : HasCompactSupport f) (j : ℕ) (v : Fin j → R3) :
    TendstoUniformly (fun n => diff j v (applyKernel (p n) f))
      (diff j v (applyKernel q f)) atTop := by
  induction j generalizing f with
  | zero => simpa only [Wrap.zero_diff] using uniform hp hq ht hc.continuous hf
  | succ j ih =>
    let u := v (Fin.last j)
    let g (x : R3) := fderiv ℝ f x u
    have hg : ContDiff ℝ ∞ g := (hc.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have he {w : R3 → ℝ} (hw : Integrable w) :
        diff (j+1) v (applyKernel w f) = diff j (Fin.init v) (applyKernel w g) :=
      funext (next_direction v (smooth hw hc hf) (fun x => integral_direction hw hc hf x u))
    simp_rw [fun n => he (hp n),he hq]
    exact ih hg (hf.fderiv_apply (𝕜 := ℝ) u) (Fin.init v)

lemma pairing_limit (hp : ∀ n, Continuous (p n)) (hq : Continuous q)
    (ht : TendstoUniformly p q atTop) (hc : Continuous f) (hf : HasCompactSupport f) :
    Tendsto (fun n => ∫ x, f x * p n x) atTop (𝓝 (∫ x, f x * q x)) := by
  let b (x : R3) := ‖f x‖ * (‖q x‖ + 1)
  have hb : Integrable b :=
    (hc.norm.mul (hq.norm.add continuous_const)).integrable_of_hasCompactSupport hf.norm.mul_right
  refine tendsto_integral_filter_of_dominated_convergence b
    (Eventually.of_forall fun n => (hc.mul (hp n)).aestronglyMeasurable) ?_ hb
    (ae_of_all _ fun x => (ht.tendsto_at x).const_mul _)
  filter_upwards [Metric.tendstoUniformly_iff.mp ht 1 one_pos] with n hn
  refine ae_of_all _ fun x => ?_
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h := hn x
  rw [dist_eq_norm] at h
  linarith [norm_sub_norm_le (p n x) (q x),norm_sub_rev (p n x) (q x)]

end
end ConformalQFT.Lattice.Bridge.Shift
