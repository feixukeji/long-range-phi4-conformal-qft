import ConformalQFT.MeshSource
import ConformalQFT.MeshSingular

/-! Weak convergence of the integrated mesh covariance and uniform
convergence of its convolution with compactly supported continuous tests. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ConformalPhi4 Shell Filter Topology
open scoped Real FourierTransform SchwartzMap

noncomputable def shift (F : ℝ → ℝ) (s : ℝ) (L k : ℕ) (f : R3 → ℝ) (x : R3) :=
  (∑' z, prefixCov F s L k z * f (x - point (L^k) z)) / ((L^k:ℕ):ℝ)^3

variable {F : 𝓢(ℝ,ℝ)} {B : 𝓢(R4,ℝ)} {u : 𝓢(R3,ℝ)} {s : ℝ} {L : ℕ}
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    (hu : ∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (profile F s ‖p‖ : ℂ))
    (hz : ∀ x, 1/128 ≤ ‖x‖ → u x = 0)
    (hs : s ∈ Ioc (3/4:ℝ) (4/5)) (hL : 1 < L)

include hB hF hn hs hL in
private lemma prefix_outside (k : ℕ) (z : Site)
    (h : point (L^k) z ∉ Metric.closedBall (0:R3) 1) : prefixCov F s L k z = 0 := by
  apply accumulated_support hB hF hn hs (by exact_mod_cast hL.le : (1:ℝ) ≤ L) k 1
  change 1/32 < ‖siteAt L k z‖
  rw [siteAt_eq]
  rw [mem_closedBall_zero_iff, not_le] at h
  exact (by norm_num : (1:ℝ)/32 < 1).trans h

include hB hF hn hu hz hs hL in
/-- Allow the test to vary along a sequence of scales. Only its values on
the unit ball need a common bound. -/
private lemma prefix_moving {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {f : R3 → ℝ} (hc : Continuous f) (w : ℕ → R3 → ℝ) {M : ℝ}
    (hm : ∀ i, ∀ x ∈ Metric.closedBall (0:R3) 1, ‖w i x‖ ≤ M)
    (hw : ∀ j : ℕ → ℕ, Tendsto j atTop atTop → ∀ (y : ℕ → R3) (x : R3),
      Tendsto y atTop (𝓝 x) → Tendsto (fun i => w (j i) (y i)) atTop (𝓝 (f x))) :
    Integrable (fun x => prefixLimit F u s x * f x) ∧
    Tendsto (fun i => (∑' z, prefixCov F s L (k i) z * w i (point (L^(k i)) z)) /
      ((L^(k i):ℕ):ℝ)^3) atTop (𝓝 (∫ x, prefixLimit F u s x * f x)) := by
  have hs' : s ∈ Icc (3/4:ℝ) (4/5) := ⟨hs.1.le, hs.2⟩
  have hl : 1 < (L:ℝ) := by exact_mod_cast hL
  have hb : 3-2*s ∈ Ioo (0:ℝ) 3 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hcont : ContinuousOn (fun x => prefixLimit F u s x * f x) ({0}ᶜ : Set R3) := by
    intro x hx
    have h₁ := uncut_continuous hs' hu hz (show x ≠ 0 from hx)
    have h₂ := (limit_smooth F hs' (Subset.refl (Ioi 1))).continuous
    exact ((h₁.sub h₂.continuousAt).mul hc.continuousAt).continuousWithinAt
  have hcomp : HasCompactSupport (fun x => prefixLimit F u s x * f x) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0:R3) (1/128)) fun x hx => ?_
    rw [mem_closedBall_zero_iff, not_le] at hx
    rw [prefixLimit, prefix_support hs' hu hz hx.le, zero_mul]
  obtain ⟨C,hC,hbound⟩ := power_bounds hB hF hn 1
  have hM : 0 < max 1 M := zero_lt_one.trans_le (le_max_left _ _)
  refine singular_riemann (H := fun i => L^(k i))
    ((tendsto_pow_atTop_atTop_of_one_lt hL).comp hk) hb (mul_pos hC hM) hcont hcomp
    (fun i z => prefixCov F s L (k i) z * w i (point (L^(k i)) z))
    (isCompact_closedBall (0:R3) 1) ?_ ?_ ?_
  · intro i z h
    rw [prefix_outside hB hF hn hs hL _ _ h, zero_mul]
  · intro i z _
    by_cases h : point (L^(k i)) z ∈ Metric.closedBall (0:R3) 1
    · have hp : |prefixCov F s L (k i) z| ≤
          C * (max ‖point (L^(k i)) z‖ ((L^(k i):ℕ):ℝ)⁻¹)^(-(3-2*s)) := by
        simpa only [prefixCov, cutRadius, point, spacing, Nat.cast_pow, Nat.cast_one, mul_one]
          using (hbound s hs L hl.le (k i) z).2
      rw [abs_mul, mul_right_comm C]
      exact mul_le_mul hp ((hm i _ h).trans (le_max_right _ _)) (abs_nonneg _) (by positivity)
    rw [prefix_outside hB hF hn hs hL _ _ h, zero_mul, abs_zero]
    positivity
  · intro j hj z x hx ht
    have ht' : Tendsto (fun i => siteAt L (k (j i)) (z i)) atTop (𝓝 x) := by
      simpa only [siteAt_eq] using ht
    have ha := accumulated_limit hB hF hn hu hz hs hl (hk.comp hj) ht' hx 1
    simp only [pow_one] at ha
    exact ha.mul (hw j hj _ x ht)

include hB hF hn hu hz hs hL in
theorem prefix_weak {f : R3 → ℝ} (hc : Continuous f) :
    Integrable (fun x => prefixLimit F u s x * f x) ∧
    Tendsto (fun k : ℕ => (∑' z, prefixCov F s L k z * f (point (L^k) z)) / ((L^k:ℕ):ℝ)^3)
      atTop (𝓝 (∫ x, prefixLimit F u s x * f x)) := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:R3) 1).exists_bound_of_continuousOn hc.continuousOn
  exact prefix_moving hB hF hn hu hz hs hL (k := id) tendsto_id hc (fun _ => f)
    (M := M) (fun _ => hM) (fun _ _ _ x hx => (hc.tendsto x).comp hx)

/-- A failure of uniform convergence would yield a sequence of bad
points in the common compact support, hence a convergent subsequence. -/
private lemma uniform_of_moving {a : ℕ → R3 → ℝ} {b : R3 → ℝ}
    (hc : Continuous b) {K : Set R3} (hK : IsCompact K) (ha : ∀ n x, x ∉ K → a n x = 0)
    (ht : ∀ k : ℕ → ℕ, Tendsto k atTop atTop → ∀ (y : ℕ → R3) (x : R3),
      Tendsto y atTop (𝓝 x) → Tendsto (fun i => a (k i) (y i)) atTop (𝓝 (b x))) :
    TendstoUniformly a b atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  rw [eventually_atTop]
  by_contra! h
  choose k hk bad using h
  choose y hy using bad
  have hmem (i : ℕ) : y i ∈ K := by
    by_contra hout
    have hb : b (y i) = 0 :=
      tendsto_nhds_unique (ht id tendsto_id (fun _ => y i) _ tendsto_const_nhds)
        (tendsto_const_nhds.congr fun n => (ha n _ hout).symm)
    have he := hy i
    rw [hb, ha _ _ hout, dist_self] at he
    exact hε.not_ge he
  obtain ⟨x,_,φ,hφ,hx⟩ := hK.tendsto_subseq hmem
  have hk' : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  have hl := ((hc.tendsto x).comp hx).dist
    (ht (k ∘ φ) (hk'.comp hφ.tendsto_atTop) (y ∘ φ) x hx)
  rw [dist_self] at hl
  exact hε.not_ge (ge_of_tendsto' hl fun i => hy (φ i))

include hB hF hn hu hz hs hL in
theorem shift_limit {f : R3 → ℝ} (hc : Continuous f) (hf : HasCompactSupport f) :
    TendstoUniformly (fun k => shift F s L k f) (fun x => ∫ y, prefixLimit F u s y * f (x-y)) atTop := by
  have hi : Integrable (prefixLimit F u s) := by
    simpa only [mul_one] using
      (prefix_weak hB hF hn hu hz hs hL (continuous_const (y := (1:ℝ)))).1
  have hlim : Continuous (fun x => ∫ y, prefixLimit F u s y * f (x-y)) :=
    hf.continuous_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hi.locallyIntegrable hc
  obtain ⟨R,hR⟩ := hf.isCompact.isBounded.exists_norm_le
  refine uniform_of_moving hlim (isCompact_closedBall (0:R3) (R+1)) ?_ ?_
  · intro k x hx
    rw [mem_closedBall_zero_iff, not_le] at hx
    have he (z : Site) : prefixCov F s L k z * f (x - point (L^k) z) = 0 := by
      by_cases hy : point (L^k) z ∈ Metric.closedBall (0:R3) 1
      · have hout : x - point (L^k) z ∉ tsupport f := by
          intro h
          linarith [norm_sub_norm_le x (point (L^k) z), mem_closedBall_zero_iff.mp hy, hR _ h]
        rw [image_eq_zero_of_notMem_tsupport hout, mul_zero]
      rw [prefix_outside hB hF hn hs hL k z hy, zero_mul]
    simp only [shift, he, tsum_zero, zero_div]
  · intro k hk y x hx
    obtain ⟨M,hM⟩ := hf.exists_bound_of_continuous hc
    exact (prefix_moving hB hF hn hu hz hs hL hk (hc.comp (continuous_const.sub continuous_id))
      (fun i t => f (y i - t)) (M := M) (fun _ _ _ => hM _)
      (fun j hj t v hv => (hc.tendsto (x-v)).comp ((hx.comp hj).sub hv))).2

end ConformalQFT.Lattice.Mesh
