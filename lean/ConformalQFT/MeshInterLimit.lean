import ConformalQFT.MeshMixed
import ConformalQFT.MeshReference
import ConformalQFT.MeshInterLimitStability

/-! Uniform approximation of the interpolated fluctuation covariance and
convergence along arbitrary pairs of moving evaluation points. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory ConformalPhi4 Set Shell Filter Topology
open scoped SchwartzMap

/-- The first frequency moment bounds the Lipschitz constant independently
of the interval of lengths, including the empty interval. -/
lemma limitKernel_lipschitz (F : 𝓢(ℝ,ℝ)) :
    ∃ C > (0:ℝ), ∀ s ∈ Icc (3/4:ℝ) (4/5), ∀ A ⊆ Ioi (1:ℝ), ∀ x y : R3,
      |limitKernel F s A x - limitKernel F s A y| ≤ C * ‖x-y‖ := by
  obtain ⟨M, hm, h⟩ := target_estimate F 1
  have hc := derivativeCost_nonneg 1
  refine ⟨derivativeCost 1 * M + 1, by positivity, fun s hs A hA x y => ?_⟩
  have hd := (limit_smooth F hs hA).differentiable (by simp)
  have hu := measurable_mixture s (measurable_target F s) A
  have hi (n : ℕ) := ((target_estimate F n).choose_spec.2 s hs A hA).2.1
  rw [← Real.norm_eq_abs]
  refine convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := limitKernel F s A) (fun z _ => hd z) (fun z _ => ?_) (mem_univ y) (mem_univ x)
  rw [← norm_iteratedFDeriv_one]
  exact (angular_bound hu hi 1 z).trans
    ((mul_le_mul_of_nonneg_left (h s hs A hA).2.2 hc).trans (le_add_of_nonneg_right zero_le_one))

private lemma displacement {d : ℝ} {x y : R3} {z w : Site}
    (hx : ‖x - d • embed z‖ < 20*d) (hy : ‖y - d • embed w‖ < 20*d) :
    ‖d • embed (z-w) - (x-y)‖ ≤ 40*d := by
  have he : embed (z-w) = embed z - embed w := by
    ext i
    exact Int.cast_sub (z i) (w i)
  rw [he, smul_sub, norm_sub_rev, show x-y - (d • embed z - d • embed w) =
    (x - d • embed z) - (y - d • embed w) by abel]
  exact (norm_sub_le _ _).trans (by linarith)

theorem interpolate_error {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (F : 𝓢(ℝ,ℝ)) :
    ∃ C > (0:ℝ), ∀ s ∈ Ioc (3/4:ℝ) (4/5), ∀ L ≥ (1:ℝ), ∀ k : ℕ, k ≠ 0 → ∀ x y : R3,
    |liftCov K (spacing L k) (fluctuation F s ((3-2*s)/2) L k) x y -
      limitKernel F s (Ioc 1 L) (x-y)| ≤ C * spacing L k := by
  obtain ⟨M, hm, hc⟩ := liftCov_compare hs hr
  obtain ⟨A, ha, he⟩ := smooth_comparison F 0
  obtain ⟨B, hb, hlip⟩ := limitKernel_lipschitz F
  refine ⟨M * (A + 40*B), by positivity, fun s h L hL k hk x y => ?_⟩
  have h₀ : s ∈ Icc (3/4:ℝ) (4/5) := ⟨h.1.le, h.2⟩
  have hH : 1 ≤ L^k := one_le_pow₀ hL
  have hd : 0 < spacing L k := inv_pos.mpr (zero_lt_one.trans_le hH)
  have hd' : spacing L k ≤ 1 := inv_le_one_of_one_le₀ hH
  rw [mul_assoc M]
  refine hc _ hd _ x y _ _ (by positivity) fun z w hz hw => ?_
  let u := spacing L k • embed (z-w)
  have hgrid : |fluctuation F s ((3-2*s)/2) L k (z-w) - limitKernel F s (Ioc 1 L) u| ≤
      A * spacing L k ^ 2 := by
    have hv := he s h₀ (L^k) hH (Ioc 1 L) Ioc_subset_Ioi_self u
    unfold u at hv
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Pi.sub_apply, spacing,
      (mesh_values F h₀ hL hk (z-w)).2] at hv
    exact hv
  have hmove := (hlip s h₀ (Ioc 1 L) Ioc_subset_Ioi_self u (x-y)).trans
    (mul_le_mul_of_nonneg_left (displacement hz hw) hb.le)
  refine (abs_sub_le _ (limitKernel F s (Ioc 1 L) u) _).trans ?_
  have hsq : spacing L k ^ 2 ≤ spacing L k := by
    rw [sq]
    exact mul_le_of_le_one_right hd.le hd'
  exact (add_le_add (hgrid.trans (mul_le_mul_of_nonneg_left hsq ha.le)) hmove).trans_eq (by ring)

theorem interpolate_limit {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (F : 𝓢(ℝ,ℝ)) {s L : ℝ} (he : s ∈ Ioc (3/4:ℝ) (4/5)) (hL : 1 < L)
    {x y : R3} {a b : ℕ → R3} (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 y)) :
    Tendsto (fun k => liftCov K (spacing L k) (fluctuation F s ((3-2*s)/2) L k) (a k) (b k))
      atTop (𝓝 (limitKernel F s (Ioc 1 L) (x-y))) := by
  obtain ⟨C, _, h⟩ := interpolate_error hs hr F
  have hc := (limit_smooth F ⟨he.1.le, he.2⟩
    (show Ioc 1 L ⊆ Ioi (1:ℝ) from Ioc_subset_Ioi_self)).continuous
  have ht : Tendsto (fun k => C * spacing L k) atTop (𝓝 0) := by
    simpa only [spacing, Pi.inv_apply, mul_zero] using
      (tendsto_pow_atTop_atTop_of_one_lt hL).inv_tendsto_atTop.const_mul C
  refine ((hc.tendsto (x-y)).comp (ha.sub hb)).congr_dist
    (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
  rw [dist_comm, Real.dist_eq]
  exact h s he L hL.le k hk.ne' (a k) (b k)

end ConformalQFT.Lattice.Mesh
