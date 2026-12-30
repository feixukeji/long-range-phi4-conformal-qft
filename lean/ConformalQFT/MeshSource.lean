import ConformalQFT.MeshKernelLimit
import ConformalQFT.MeshBlocks
import ConformalQFT.MeshDyadic

/-! The covariance of all integrated fluctuations at the observation
scale. Telescoping the covariance split identifies its off-diagonal
limit, and the diagonal contributes to the uniform variation bound. -/
open MeasureTheory Set Filter Topology
open scoped FourierTransform SchwartzMap Real
namespace ConformalQFT.Lattice.Mesh
open ConformalPhi4 Shell
noncomputable section
set_option maxHeartbeats 1400000

def prefixCov (F : ℝ → ℝ) (s L : ℝ) (k : ℕ) := accumulated F s L k 1
def prefixLimit (F : ℝ → ℝ) (u : R3 → ℝ) (s : ℝ) (x : R3) :=
  uncut s u x - limitKernel F s (Ioi 1) x

variable {F : 𝓢(ℝ,ℝ)} {B : 𝓢(R4,ℝ)} {u : 𝓢(R3,ℝ)} {s L : ℝ} {x : R3}

lemma siteAt_eq (L k : ℕ) (z : Site) :
    siteAt (L:ℝ) k z = point (L^k) z := by simp only [siteAt,point,spacing,Nat.cast_pow]

lemma prefix_integral (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    (hs : s ∈ Ioc (3/4:ℝ) (4/5)) (hL : 1 ≤ L) {k : ℕ} (hk : k ≠ 0) (z : Site) :
    prefixCov F s L k z = (L^k)^(3-2*s) * ∫ r in Ioc (0:ℝ) (L^k), kernel F s r z / r := by
  have hs' : s ∈ Ioo (3/4:ℝ) 1 := ⟨hs.1,by linarith [hs.2]⟩
  have hl := zero_le_one.trans (one_le_pow₀ (n := k) hL)
  obtain ⟨hi,h⟩ := kernel_partition hs' F.continuous.measurable hn z
  rw [← Ioc_union_Ioi_eq_Ioi hl,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hl))] at h
  simp only [prefixCov,accumulated,pow_one,covariance_zero hs' F.continuous.measurable hn]
  simp only [covariance,block,lower,if_neg hk,show 2*((3-2*s)/2) = 3-2*s by ring]
  rw [← h,mul_add,add_sub_cancel_right]

lemma uncut_continuous (hs : s ∈ Icc (3/4:ℝ) (4/5))
    (hu : ∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (profile F s ‖p‖ : ℂ))
    (hz : ∀ x, 1/128 ≤ ‖x‖ → u x = 0) (hx : x ≠ 0) :
    ContinuousAt (uncut s u) x := by
  let R := ‖x‖⁻¹
  have hp : 0 < R := inv_pos.mpr (norm_pos_iff.mpr hx)
  have he : 1/128 < ‖R • x‖ := by
    rw [norm_smul_of_nonneg hp.le,show R * ‖x‖ = 1 from inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    norm_num
  have hc := ((limit_smooth F hs (Subset.refl (Ioi 1))).continuous.comp
    (continuous_const_smul R)).const_mul (R^(3-2*s))
  refine hc.continuousAt.congr ?_
  filter_upwards [((continuous_const_smul R).norm.tendsto x).eventually_const_lt he] with y hy
  exact (uncut_eq hs hu hz hp hy.le).symm

lemma prefix_support (hs : s ∈ Icc (3/4:ℝ) (4/5))
    (hu : ∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (profile F s ‖p‖ : ℂ))
    (hz : ∀ x, 1/128 ≤ ‖x‖ → u x = 0) (hx : 1/128 ≤ ‖x‖) :
    uncut s u x - limitKernel F s (Ioi 1) x = 0 := by
  have he := uncut_eq hs hu hz one_pos (x := x) (by simpa using hx)
  rwa [Real.one_rpow,one_mul,one_smul,← sub_eq_zero] at he

variable (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)

include hB hF hn in
theorem kernel_variation (j : ℕ) {b : ℝ} (hb : b ∈ Ioo (0:ℝ) 3) :
    ∃ C > (0:ℝ), ∀ s ∈ Ioc (3/4:ℝ) (4/5), ∀ L ≥ (1:ℝ), ∀ k : ℕ,
      ∀ r ∈ Icc (spacing L k) 1, ∀ E : Finset Site, (∀ z ∈ E, ‖siteAt L k z‖ ≤ r) →
      (spacing L k)^3 * (∑ z ∈ E, |accumulated F s L k j z| *
        (cutRadius (spacing L k) z)^((3-2*s)*j-b)) ≤ C * r^(3-b) := by
  obtain ⟨C,hC,h⟩ := power_bounds hB hF hn j
  obtain ⟨D,hD,hd⟩ := dyadic_bound hb
  refine ⟨C*D,by positivity,fun s hs L hL k r hr E he => ?_⟩
  have hl := zero_lt_one.trans_le hL
  have hp : 0 < spacing L k := by unfold spacing; positivity
  rw [mul_assoc C]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hd _ hp r hr.1 E he) hC.le)
  rw [mul_left_comm C,Finset.mul_sum (a := C)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (pow_nonneg hp.le 3)
  have hz : 0 < cutRadius (spacing L k) z := hp.trans_le (le_max_right ..)
  refine (mul_le_mul_of_nonneg_right (h s hs L hL k z).2
    (Real.rpow_nonneg hz.le _)).trans_eq ?_
  rw [mul_assoc,← Real.rpow_add hz,show -((3-2*s)*j) + ((3-2*s)*j-b) = -b by ring]
  rfl

include hB hF hn in
theorem prefix_variation :
    ∃ C > (0:ℝ), ∀ s ∈ Ioc (3/4:ℝ) (4/5), ∀ L ≥ (1:ℝ), ∀ k : ℕ, ∀ E : Finset Site,
      (spacing L k)^3 * (∑ z ∈ E, |prefixCov F s L k z|) ≤ C := by
  obtain ⟨C,hC,h⟩ := kernel_variation hB hF hn 1 (by norm_num : (3/2:ℝ) ∈ Ioo 0 3)
  refine ⟨C,hC,fun s hs L hL k E => ?_⟩
  have hl := zero_lt_one.trans_le hL
  have hp : 0 < spacing L k := by unfold spacing; positivity
  have hp' : spacing L k ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL)
  let S := E.filter fun z => ‖siteAt L k z‖ ≤ 1
  have he (z) (hz : z ∈ S) : ‖siteAt L k z‖ ≤ 1 := (Finset.mem_filter.mp hz).2
  have hu := h s hs L hL k 1 ⟨hp',le_rfl⟩ S he
  rw [Real.one_rpow,mul_one] at hu
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp.le 3)) hu
  rw [← Finset.sum_subset (show S ⊆ E from Finset.filter_subset _ _) (by
    intro z hze hz
    have hv : 1 < ‖siteAt L k z‖ := lt_of_not_ge fun hh => hz (Finset.mem_filter.mpr ⟨hze,hh⟩)
    rw [prefixCov,accumulated_support hB hF hn hs hL k 1
      ((by norm_num : (1:ℝ)/32 < 1).trans hv),abs_zero])]
  refine Finset.sum_le_sum fun z hz => le_mul_of_one_le_right (abs_nonneg _) ?_
  exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hp.trans_le (le_max_right ..))
    (max_le (he z hz) hp') (by linarith [hs.1])

end
end ConformalQFT.Lattice.Mesh
