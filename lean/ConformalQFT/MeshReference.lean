import ConformalQFT.MeshSource
import ConformalQFT.ShellLong
import ConformalPhi4.PremiseReference

/-! Matching the lattice reference covariance to the scale convention
of the continuum construction. The value and derivative estimates use
absolute moments and are uniform in the shell exponent. -/
open MeasureTheory Set Filter Topology
open scoped FourierTransform SchwartzMap Real Pointwise ContDiff
namespace ConformalQFT.Lattice.Mesh
open ConformalPhi4 Shell Cov141
noncomputable section
set_option maxHeartbeats 1300000

def low (F : ℝ → ℝ) (s : ℝ) := limitKernel F s (Ioi 1)

def limitAdded (F : ℝ → ℝ) (s L : ℝ) (j : ℕ) (x : R3) :=
  (L^(3-2*s) * low F s (L • x))^j - (low F s x)^j

variable {F : 𝓢(ℝ,ℝ)} {u : 𝓢(R3,ℝ)} {s L : ℝ}

lemma low_eq (hs : s ∈ Icc (3/4:ℝ) (4/5))
    (hu : ∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (profile F s ‖p‖ : ℂ)) :
    low F s = PU (3-2*s) u 0 1 := by
  funext x
  rw [low,target_formula hs hu (Subset.refl _),length_inversion]

theorem limitAdded_support (hs : s ∈ Icc (3/4:ℝ) (4/5))
    (hu : ∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (profile F s ‖p‖ : ℂ))
    (hz : ∀ x, 1/128 ≤ ‖x‖ → u x = 0) (hL : 1 ≤ L) (j : ℕ)
    {x : R3} (hx : 1/128 ≤ ‖x‖) : limitAdded F s L j x = 0 := by
  have hp := zero_lt_one.trans_le hL
  have he := uncut_eq hs hu hz hp (x := x) (by
    rw [norm_smul_of_nonneg hp.le]
    exact hx.trans (le_mul_of_one_le_left (norm_nonneg _) hL))
  rw [limitAdded,low,← he,sub_eq_zero.mp (prefix_support hs hu hz hx),sub_self]

lemma limitAdded_reference (hs : s ∈ Icc (3/4:ℝ) (4/5))
    (hu : ∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (profile F s ‖p‖ : ℂ)) (L : ℝ) :
    36 * (∫ x, limitAdded F s L 2 x) =
      referenceA MeasureTheory.volume (3-2*s) u L := by
  simp only [limitAdded,low_eq hs hu,referenceA]

theorem low_derivatives (F : 𝓢(ℝ,ℝ)) (n : ℕ) :
    ∃ C > (0:ℝ), ∀ s ∈ Icc (3/4:ℝ) (4/5), ∀ x : R3,
      ‖iteratedFDeriv ℝ n (low F s) x‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := target_estimate F n
  have hc := derivativeCost_nonneg n
  refine ⟨derivativeCost n * C + 1, by positivity,fun s hs x => ?_⟩
  have hm := measurable_mixture s (measurable_target F s) (Ioi 1)
  refine (angular_bound hm (fun j => ?_) n x).trans ?_
  · exact ((target_estimate F j).choose_spec.2 s hs _ (Subset.refl _)).2.1
  exact (mul_le_mul_of_nonneg_left (h s hs _ (Subset.refl _)).2.2 hc).trans
    (le_add_of_nonneg_right zero_le_one)

theorem all_derivatives (F : 𝓢(ℝ,ℝ)) (n : ℕ) :
    ∃ C > (0:ℝ), ∀ s ∈ Ioc (3/4:ℝ) (4/5), ∀ L ≥ (1:ℝ), ∀ k : ℕ,
      let f := angular (spectrum F s L k)
      ContDiff ℝ ∞ f ∧ ∀ x : R3, ‖iteratedFDeriv ℝ n f x‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := spectrum_moments F n
  have hc := derivativeCost_nonneg n
  refine ⟨derivativeCost n * C + 1, by positivity,fun s hs L hL k => ?_⟩
  have hm := measurable_spectrum F s L k
  have hi (j : ℕ) := ((spectrum_moments F j).choose_spec.2 s hs L hL k).1
  exact ⟨smooth_angular hm hi,fun x => (angular_bound hm hi n x).trans
    ((mul_le_mul_of_nonneg_left (h s hs L hL k).2 hc).trans
      (le_add_of_nonneg_right zero_le_one))⟩

theorem low_lipschitz (F : 𝓢(ℝ,ℝ)) :
    ∃ C > (0:ℝ), ∀ s ∈ Icc (3/4:ℝ) (4/5), ∀ x y : R3,
      |low F s x - low F s y| ≤ C * ‖x-y‖ := by
  obtain ⟨C,hC,h⟩ := low_derivatives F 1
  refine ⟨C,hC,fun s hs x y => ?_⟩
  have hd := (limit_smooth F hs (Subset.refl (Ioi 1))).differentiable (by simp)
  rw [← Real.norm_eq_abs]
  refine convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := low F s) (C := C)
    (fun z _ => hd z) (fun z _ => ?_) (mem_univ y) (mem_univ x)
  simpa only [norm_iteratedFDeriv_one] using h s hs z

/-- The comparison includes depth zero, where the right side is of
order one. A common constant also bounds both values. -/
theorem low_estimates (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1) :
    ∃ C > (0:ℝ), ∀ s ∈ Ioc (3/4:ℝ) (4/5), ∀ L ≥ (1:ℝ), ∀ k : ℕ, ∀ z : Site,
      let c := covariance F s ((3-2*s)/2) L k z
      |c| ≤ C ∧ (∀ x, |low F s x| ≤ C) ∧
        |c - low F s (siteAt L k z)| ≤ C * (spacing L k)^2 := by
  obtain ⟨A,hA,ha⟩ := low_derivatives F 0
  obtain ⟨B,hB,hb⟩ := all_derivatives F 0
  obtain ⟨D,hD,hd⟩ := smooth_comparison F 0
  refine ⟨A+B+D,by positivity,fun s hs L hL k z => ?_⟩
  have hs' : s ∈ Icc (3/4:ℝ) (4/5) := ⟨hs.1.le,hs.2⟩
  have hu (x) : |low F s x| ≤ A := by
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using ha s hs' x
  have hc : |covariance F s ((3-2*s)/2) L k z| ≤ B := by
    rw [← spectrum_value hn hs hL]
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using (hb s hs L hL k).2
      ((L^k)⁻¹ • embed z)
  refine ⟨hc.trans (by linarith),fun x => (hu x).trans (by linarith),?_⟩
  by_cases hk : k = 0
  · subst k
    simp only [spacing,pow_zero,inv_one,one_pow,mul_one]
    exact (abs_sub _ _).trans ((add_le_add hc (hu _)).trans (by linarith))
  have he := hd s hs' (L^k) (one_le_pow₀ hL) _ (Subset.refl (Ioi 1)) (siteAt L k z)
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,Pi.sub_apply,siteAt,spacing,
    (mesh_values F hs' hL hk z).1] at he
  exact he.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

end
end ConformalQFT.Lattice.Mesh
