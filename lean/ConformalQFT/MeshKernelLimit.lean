import ConformalQFT.MeshKernels

/-! Away from the diagonal a fixed number of shells suffices. Earlier
terms vanish exactly by finite range, so no limit of a singular sum is
needed to identify the transported kernel at converging mesh points. -/
open MeasureTheory Set Filter Topology
open scoped FourierTransform SchwartzMap Real
namespace ConformalQFT.Lattice.Mesh
open ConformalPhi4 Shell
noncomputable section
set_option maxHeartbeats 1500000

def uncut (s : ℝ) (u : R3 → ℝ) (x : R3) :=
  ∫ r in Ioi (0:ℝ), r^(2*s-4) * u (r⁻¹ • x)

def siteAt (L : ℝ) (k : ℕ) (z : Site) := spacing L k • embed z

variable {F : 𝓢(ℝ,ℝ)} {B : 𝓢(R4,ℝ)} {u : 𝓢(R3,ℝ)} {s L : ℝ} {x : R3}

lemma uncut_eq (hs : s ∈ Icc (3/4:ℝ) (4/5))
    (hu : ∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (profile F s ‖p‖ : ℂ))
    (hz : ∀ x, 1/128 ≤ ‖x‖ → u x = 0)
    {R : ℝ} (hr : 0 < R) (hx : 1/128 ≤ ‖R • x‖) :
    uncut s u x = R^(3-2*s) * limitKernel F s (Ioi 1) (R • x) := by
  let f (r : ℝ) := r^(2*s-4) * u (r⁻¹ • x)
  have he : uncut s u x = ∫ r in Ioi R⁻¹, f r := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (Ioi_subset_Ioi (inv_nonneg.mpr hr.le)) ?_
    rintro t ⟨ht,ht'⟩
    have ht₀ : 0 < t := ht
    have ht₁ : t ≤ R⁻¹ := le_of_not_gt ht'
    have hle := inv_anti₀ ht₀ ht₁
    rw [inv_inv] at hle
    have hn : ‖R • x‖ ≤ ‖t⁻¹ • x‖ := by
      rw [norm_smul_of_nonneg hr.le,norm_smul_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    simp only [hz _ (hx.trans hn),mul_zero]
  have h := integral_comp_mul_left_Ioi' f 1 (inv_pos.mpr hr)
  rw [mul_one,smul_eq_mul] at h
  rw [he,← h,target_formula hs hu (Subset.refl (Ioi 1)),← integral_const_mul,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r h' => ?_
  have h₀ : 0 < r := zero_lt_one.trans h'
  unfold f
  rw [Real.mul_rpow (by positivity) h₀.le,Real.inv_rpow hr.le,← Real.rpow_neg hr.le,
    mul_inv_rev,inv_inv,mul_smul,← mul_assoc,← mul_assoc,← Real.rpow_neg_one R,
    ← Real.rpow_add hr,show -1 + -(2*s-4) = 3-2*s by ring,mul_assoc]

lemma site_shift (hL : 1 < L) {m k : ℕ} (hm : m ≤ k) (z : Site) :
    siteAt L (k-m) z = (L^m) • siteAt L k z := by
  have hp := zero_lt_one.trans hL
  rw [siteAt,siteAt,smul_smul,spacing,spacing,pow_sub₀ _ hp.ne' hm,mul_inv_rev,inv_inv]

theorem covariance_limit (F : 𝓢(ℝ,ℝ)) (hs : s ∈ Icc (3/4:ℝ) (4/5)) (hL : 1 < L)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {z : ℕ → Site}
    (hx : Tendsto (fun n => siteAt L (k n) (z n)) atTop (𝓝 x)) :
    Tendsto (fun n => covariance F s ((3-2*s)/2) L (k n) (z n))
      atTop (𝓝 (limitKernel F s (Ioi 1) x)) := by
  let f := limitKernel F s (Ioi 1)
  let y (n) := siteAt L (k n) (z n)
  have h := ((limit_smooth F hs (Subset.refl (Ioi 1))).continuous.tendsto x).comp hx
  obtain ⟨C,hC,hb⟩ := smooth_comparison F 0
  have ht := (tendsto_pow_atTop_atTop_of_one_lt hL).comp hk
  have hh : Tendsto (fun n => C * (L^(k n))⁻¹^2) atTop (𝓝 0) := by
    simpa using (ht.inv_tendsto_atTop.pow 2).const_mul C
  refine h.congr_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hh)
  filter_upwards [hk.eventually (eventually_gt_atTop 0)] with n hn
  have he := hb s hs (L^(k n)) (one_le_pow₀ hL.le) _ (Subset.refl (Ioi 1)) (y n)
  rw [norm_iteratedFDeriv_zero,Pi.sub_apply] at he
  change dist (f (y n)) (covariance F s ((3-2*s)/2) L (k n) (z n)) ≤ _
  rw [dist_comm,dist_eq_norm,← (mesh_values F hs hL.le hn.ne' (z n)).1]
  exact he

lemma initial_rescale
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    (hs : s ∈ Ioc (3/4:ℝ) (4/5)) (hL : 1 < L)
    {m k : ℕ} (hm : m ≤ k) (z : Site)
    (hz : 1/32 < ‖(L^m) • siteAt L k z‖) :
    let Δ := (3-2*s)/2
    (L^k)^(2*Δ) * covariance F s Δ L 0 z =
      (L^m)^(2*Δ) * covariance F s Δ L (k-m) z := by
  intro Δ
  rw [← site_shift hL hm] at hz
  have hv := accumulated_support hB hF hn hs hL.le (k-m) 1 (z := z) hz
  simp only [accumulated,pow_one,sub_eq_zero] at hv
  have he : (L^k)^(2*Δ) = (L^m)^(2*Δ) * (L^(k-m))^(2*Δ) := by
    have hp := zero_lt_one.trans hL
    rw [← Real.mul_rpow (by positivity) (by positivity),← pow_add,Nat.add_sub_of_le hm]
  rw [he,mul_assoc,hv]

theorem accumulated_limit
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    (hu : ∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (profile F s ‖p‖ : ℂ))
    (hz : ∀ x, 1/128 ≤ ‖x‖ → u x = 0)
    (hs : s ∈ Ioc (3/4:ℝ) (4/5)) (hL : 1 < L)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {z : ℕ → Site}
    (hx : Tendsto (fun n => siteAt L (k n) (z n)) atTop (𝓝 x)) (hne : x ≠ 0) (j : ℕ) :
    Tendsto (fun n => accumulated F s L (k n) j (z n)) atTop
      (𝓝 ((uncut s u x)^j - (limitKernel F s (Ioi 1) x)^j)) := by
  have hp := zero_lt_one.trans hL
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt ((1/32:ℝ)/‖x‖) hL
  have hpos := pow_pos hp m
  have hm' : 1/32 < ‖L^m • x‖ := by
    rw [norm_smul_of_nonneg hpos.le]
    exact (div_lt_iff₀ (norm_pos_iff.mpr hne)).mp hm
  have hy : Tendsto (fun n => (L^m) • siteAt L (k n) (z n)) atTop (𝓝 ((L^m) • x)) :=
    tendsto_const_nhds.smul hx
  have hx' : Tendsto (fun n => siteAt L (k n-m) (z n)) atTop (𝓝 ((L^m) • x)) := by
    refine hy.congr' ?_
    filter_upwards [hk.eventually (eventually_ge_atTop m)] with n hnm
    exact (site_shift hL hnm _).symm
  have hk' : Tendsto (fun n => k n-m) atTop atTop := by
    refine tendsto_atTop.2 fun r => ?_
    filter_upwards [hk.eventually (eventually_ge_atTop (r+m))] with n hn using by omega
  have hs' : s ∈ Icc (3/4:ℝ) (4/5) := ⟨hs.1.le,hs.2⟩
  rw [uncut_eq hs' hu hz hpos (by linarith)]
  have h := (covariance_limit F hs' hL hk' hx').const_mul ((L^m)^(3-2*s))
  refine ((h.pow j).sub ((covariance_limit F hs' hL hk hx).pow j)).congr' ?_
  filter_upwards [hk.eventually (eventually_ge_atTop m),hy.norm.eventually_const_lt hm']
    with n hnm hh
  rw [accumulated,initial_rescale hB hF hn hs hL hnm _ hh,
    show 2*((3-2*s)/2) = 3-2*s by ring]

end
end ConformalQFT.Lattice.Mesh
