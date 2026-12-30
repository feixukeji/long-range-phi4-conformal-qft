import ConformalPhi4.WardTraceWeak

/-! Smooth the compactly supported traces in a tube about the segment.
Inside the tube differentiation agrees with smoothing the next trace. -/
open MeasureTheory Filter Topology Metric
open scoped ContDiff Convolution InnerProductSpace ENNReal
namespace ConformalPhi4.BMS.Spatial
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 700000

variable {σ L : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} (φ : Field σ hσ X) (x : X)

variable {r : ℝ} (hr : 0 < r)

lemma kernel_smooth : ContDiff ℝ ∞ (pmoll r hr : E3 → ℝ) :=
  contDiff_prodFun fun _ => moll_smooth _ _

lemma kernel_compact : HasCompactSupport (pmoll r hr : E3 → ℝ) :=
  hasCompactSupport_prodFun fun _ => (bump r hr).hasCompactSupport_normed

def smooth (a : Low) : Sm :=
  ⟨(pmoll r hr : E3 → ℝ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] loc φ x a,
    (kernel_compact hr).contDiff_convolution_left _ (kernel_smooth hr)
      (loc_int φ x a).locallyIntegrable⟩

include hr in
theorem smooth_limit (a : Low) {z : E3} (hz : z ∈ cubeInterior x.val) :
    Tendsto (fun n : ℕ => (smooth φ x (r := r / (n+1)) (by positivity) a : E3 → ℝ) z)
      atTop (𝓝 (fieldTrace φ x a z)) := by
  have hm := tendsto_pmoll_conv (loc_int φ x a).aestronglyMeasurable (loc_cont φ x a hz) hr
  have h : loc φ x a z = fieldTrace φ x a z :=
    Set.indicator_of_mem (cubeInterior_subset_cb x.val hz) _
  rw [h] at hm
  exact hm

theorem smooth_bound (a : Low) (z : E3) :
    |(smooth φ x hr a : E3 → ℝ) z| ≤ directionNorm σ hσ X φ := by
  let b := directionNorm σ hσ X φ
  have h₀ (u : E3) : 0 ≤ pmoll r hr u := by
    unfold pmoll prodFun
    exact Finset.prod_nonneg fun _ _ => moll_nonneg _ _ _
  have hi : Integrable (pmoll r hr : E3 → ℝ) volume := (kernel_smooth hr).continuous.integrable_of_hasCompactSupport (kernel_compact hr)
  have hu : (∫ y : E3, pmoll r hr y) = 1 := by
    change (∫ y : E3, ∏ i, moll r hr (y i)) = _
    rw [integral_fintype_prod_volume_eq_prod (fun (_ : Fin 3) t => moll r hr t)]
    simp [moll_integral]
  change |∫ t, pmoll r hr t * loc φ x a (z-t)| ≤ b
  refine (norm_integral_le_integral_norm (μ := volume) (fun t : E3 => pmoll r hr t * loc φ x a (z-t))).trans ?_
  have h : Integrable (fun t => pmoll r hr t * loc φ x a (z-t)) volume :=
    (kernel_compact hr).convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (kernel_smooth hr).continuous (loc_int φ x a).locallyIntegrable z
  refine (integral_mono h.norm (hi.mul_const b) (fun t => ?_)).trans_eq ?_
  · rw [norm_mul,Real.norm_of_nonneg (h₀ t),Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (loc_bound φ x a _) (h₀ _)
  · rw [integral_mul_const,hu,one_mul]

theorem smooth_partial {a b : Low} {j : Fin 3}
    (hp : IsPartial (loc φ x a) (loc φ x b) j (cubeInterior x.val))
    {z : E3} (hz : closedBall z r ⊆ cubeInterior x.val) :
    (pd j (smooth φ x hr a) : E3 → ℝ) z = (smooth φ x hr b : E3 → ℝ) z := by
  let f := (pmoll r hr : E3 → ℝ)
  let test : Sm := ⟨fun u => f (z-u),(kernel_smooth hr).comp (contDiff_const.sub contDiff_id)⟩
  have ht : tsupport (test:E3 → ℝ) ⊆ cubeInterior x.val :=
    (tsupport_prodFun_subset (fun i t => moll r hr (z i - t))).trans
      (isProdTest_moll hr hz).support
  have hd (u : E3) : (pd j test : E3 → ℝ) u = - fderiv ℝ f (z-u) (ev j) := by
    have h₁ : HasFDerivAt (fun y : E3 => z-y) (-(ContinuousLinearMap.id ℝ E3)) u :=
      (hasFDerivAt_id (𝕜 := ℝ) u).const_sub z
    have h₂ := ((kernel_smooth hr).differentiable (by simp) (z-u)).hasFDerivAt
    exact (congrArg (fun D : E3 →L[ℝ] ℝ => D (ev j)) (h₂.comp u h₁).fderiv).trans
      (by simp [f])
  obtain ⟨D,hD,hv⟩ := exists_hasFDerivAt_conv volume (kernel_compact hr)
    ((kernel_smooth hr).of_le (by simp)) (loc_int φ x a).locallyIntegrable z (ev j)
  have he := hp test ht
  simp only [hd,neg_mul,integral_neg,neg_inj] at he
  rw [pd_apply]
  change fderiv ℝ (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] loc φ x a) z (ev j) =
    (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] loc φ x b) z
  rw [hD.fderiv,hv,convolution_eq_swap]
  exact he

end
end ConformalPhi4.BMS.Spatial
