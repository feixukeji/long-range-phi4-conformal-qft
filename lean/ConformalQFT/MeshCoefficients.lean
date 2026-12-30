import ConformalQFT.MeshComparison
import ConformalQFT.MeshQuadrature

/-! Mesh integrals of the new extraction kernels. The midpoint error
is summable over all steps, including the bare step. -/
open MeasureTheory Set Filter Topology
open scoped FourierTransform SchwartzMap Real
namespace ConformalQFT.Lattice.Mesh
open ConformalPhi4 Shell Cov141
open private corner_tendsto from ConformalQFT.MeshRiemann
noncomputable section
set_option maxHeartbeats 1300000

def localIntegral (F : ℝ → ℝ) (s : ℝ) (L k j : ℕ) :=
  (∑' z, added F s L k j z) / ((L^(k+1):ℕ):ℝ)^3

def a₂ (F : ℝ → ℝ) (s : ℝ) (L k : ℕ) := 36 * localIntegral F s L k 2
def a₃ (F : ℝ → ℝ) (s : ℝ) (L k : ℕ) := 48 * localIntegral F s L k 3

variable {F : 𝓢(ℝ,ℝ)} {B : 𝓢(R4,ℝ)}
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    {L : ℕ}

include hB hF hn in
theorem integral_comparison (hL : 1 ≤ L) (j : ℕ) :
    ∃ C > (0:ℝ), ∀ s ∈ Ioc (3/4:ℝ) (4/5), ∀ k : ℕ,
      |localIntegral F s L k j - ∫ x, limitAdded F s L j x| ≤ C * spacing L k := by
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hp := zero_lt_one.trans_le hl
  obtain ⟨A,hA,ha⟩ := added_comparison hn hl j
  obtain ⟨C,hC,h⟩ := quadrature
  refine ⟨C*(A+A),by positivity, fun s hs k => ?_⟩
  have hs' : s ∈ Icc (3/4:ℝ) (4/5) := ⟨hs.1.le,hs.2⟩
  have hr (x : R3) (hx : 1 ≤ ‖x‖) : limitAdded F s L j x = 0 := by
    have ht : 1/32 < ‖x‖ := by linarith
    by_cases h₁ : 1 < (L:ℝ)
    · let H (n : ℕ) := L^n
      let z (n : ℕ) : Site := fun i => ⌊x i * H n⌋
      have hH : Tendsto H atTop atTop := tendsto_pow_atTop_atTop_of_one_lt
        (show 1 < L by exact_mod_cast h₁)
      have hy : Tendsto (fun n => siteAt (L:ℝ) n (z n)) atTop (𝓝 x) := by
        simpa only [siteAt_eq] using! corner_tendsto hH x.ofLp
      have hd : Tendsto (fun k : ℕ => A * spacing (L:ℝ) k ^ 2) atTop (𝓝 0) := by
        simpa [spacing] using ((tendsto_pow_atTop_atTop_of_one_lt h₁).inv_tendsto_atTop.pow
          2).const_mul A
      have hsuc := hy.comp (tendsto_add_atTop_nat 1)
      have hc := (limit_smooth F hs' (Subset.refl (Ioi 1))).continuous
      have hv : Continuous (limitAdded F s L j) := by
        unfold limitAdded low
        fun_prop
      apply abs_eq_zero.mp
      refine le_antisymm (le_of_tendsto_of_tendsto ((hv.tendsto _).comp hsuc).abs hd ?_)
        (abs_nonneg _)
      filter_upwards [hsuc.norm.eventually_const_lt ht] with n hnx
      have he := (ha s hs).2 n (z (n+1))
      rw [added_support hB hF hn hs hl _ _ hnx,zero_sub,abs_neg] at he
      exact he
    · simp [show L = 1 by exact_mod_cast le_antisymm (le_of_not_gt h₁) hl,limitAdded]
  refine (h (L^(k+1)) (pow_pos hL _) A (A*spacing L k ^ 2) hA.le (by positivity)
    (limitAdded F s L j) (added F s L k j) hr (fun z hz => ?_) (ha s hs).1
    (fun z => by rw [← siteAt_eq]; exact (ha s hs).2 k z)).trans ?_
  · rw [← siteAt_eq] at hz
    exact added_support hB hF hn hs hl k j ((by norm_num : (1:ℝ)/32 < 1).trans_le hz)
  rw [mul_assoc,add_mul,Nat.cast_pow]
  refine mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (spacing_anti hl k.le_succ) hA.le)
    (mul_le_mul_of_nonneg_left ?_ hA.le)) hC.le
  exact pow_le_of_le_one (by unfold spacing; positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ hl)) (by decide)

include hB hF hn in
theorem a₂_comparison (hL : 1 ≤ L) :
    ∃ C > (0:ℝ), ∀ s ∈ Ioc (3/4:ℝ) (4/5), ∀ u : 𝓢(R3,ℝ),
      (∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (profile F s ‖p‖ : ℂ)) → ∀ k : ℕ,
      |a₂ F s L k - referenceA MeasureTheory.volume (3-2*s) u L| ≤ C * spacing L k := by
  obtain ⟨C,hC,h⟩ := integral_comparison hB hF hn hL 2
  refine ⟨36*C,by positivity,fun s hs u hu k => ?_⟩
  rw [a₂,← limitAdded_reference ⟨hs.1.le,hs.2⟩ hu,← mul_sub,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 36),mul_assoc]
  exact mul_le_mul_of_nonneg_left (h s hs k) (by norm_num)

end
end ConformalQFT.Lattice.Mesh
