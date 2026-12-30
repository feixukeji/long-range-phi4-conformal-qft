import ConformalQFT.ShellIntegrated

/-! A continuous extension for estimates, distinct from the finite-range
cardinal interpolant. Its deviation from the continuum kernel gains the
square of the mesh size in every derivative. -/
open MeasureTheory Set Filter Topology
open scoped Real InnerProductSpace SchwartzMap ContDiff
namespace ConformalQFT.Lattice.Shell
open ConformalPhi4
noncomputable section
set_option maxHeartbeats 1600000

def target (F : ℝ → ℝ) (s : ℝ) : Bands := fun _ p => profile F s ‖p‖
def grid (F : ℝ → ℝ) (s H : ℝ) : Bands := fun r => scaledBand F s (H*r)
def error (F : ℝ → ℝ) (s H : ℝ) : Bands := grid F s H - target F s
def extension (F : ℝ → ℝ) (s H : ℝ) (A : Set ℝ) := synthesis s (grid F s H) A
def limitKernel (F : ℝ → ℝ) (s : ℝ) (A : Set ℝ) := synthesis s (target F s) A

variable {s H : ℝ} {A : Set ℝ} {W : Bands}

lemma measurable_target (F : 𝓢(ℝ,ℝ)) (s : ℝ) : Measurable (Function.uncurry (target F s)) :=
  (measurable_profile F.continuous.measurable s).comp measurable_snd.norm

lemma measurable_error (F : 𝓢(ℝ,ℝ)) (s H : ℝ) : Measurable (Function.uncurry (error F s H)) :=
  ((measurable_scaledBand F.continuous.measurable s).comp
    ((measurable_const.mul measurable_fst).prodMk measurable_snd)).sub (measurable_target F s)

lemma target_estimate (F : 𝓢(ℝ,ℝ)) (n : ℕ) :
    ∃ C > (0:ℝ), ∀ s ∈ Icc (3/4:ℝ) (4/5), ∀ A ⊆ Ioi (1:ℝ),
      let W := target F s
      Integrable (fun q : ℝ × R3 => dilation s W q.1 q.2 * ‖q.2‖^n)
          ((volume.restrict A).prod volume) ∧
        Integrable (fun p => |mixture s W A p| * ‖p‖^n) ∧
        (∫ p, |mixture s W A p| * ‖p‖^n) ≤ C := by
  obtain ⟨C,hC,h⟩ := weighted_profile F n
  exact ⟨C,hC,fun s hs _ hA =>
    mixture_moment (by linarith [hs.2]) hC.le hA (measurable_target F s) (fun _ _ => h s hs)⟩

lemma error_estimate (F : 𝓢(ℝ,ℝ)) (n : ℕ) :
    ∃ C > (0:ℝ), ∀ s ∈ Icc (3/4:ℝ) (4/5), ∀ H ≥ (1:ℝ), ∀ A ⊆ Ioi (1:ℝ),
      let W := error F s H
      Integrable (fun q : ℝ × R3 => dilation s W q.1 q.2 * ‖q.2‖^n)
          ((volume.restrict A).prod volume) ∧
        Integrable (fun p => |mixture s W A p| * ‖p‖^n) ∧
        (∫ p, |mixture s W A p| * ‖p‖^n) ≤ C * H⁻¹^2 := by
  obtain ⟨C,hC,h⟩ := weighted_error F n
  refine ⟨C,hC,fun s hs H hH A hA =>
    mixture_moment (by linarith [hs.2]) (by positivity) hA
      (measurable_error F s H) (fun r hr => ?_)⟩
  have hp : 0 < H := zero_lt_one.trans_le hH
  have he : H ≤ H*r := le_mul_of_one_le_right hp.le hr
  obtain ⟨hi,hb⟩ := h s hs (H*r) (hH.trans he)
  exact ⟨hi,hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by positivity) (inv_anti₀ hp he) _) hC.le)⟩

lemma target_integrable (F : 𝓢(ℝ,ℝ)) (hs : s ∈ Icc (3/4:ℝ) (4/5)) (hA : A ⊆ Ioi 1) :
    Integrable (Function.uncurry (dilation s (target F s))) ((volume.restrict A).prod volume) := by
  obtain ⟨_,_,h⟩ := target_estimate F 0
  simpa only [pow_zero,mul_one] using! (h s hs A hA).1

lemma grid_integrable (F : 𝓢(ℝ,ℝ)) (hs : s ∈ Icc (3/4:ℝ) (4/5)) (hH : 1 ≤ H)
    (hA : A ⊆ Ioi 1) :
    Integrable (Function.uncurry (dilation s (grid F s H))) ((volume.restrict A).prod volume) := by
  obtain ⟨_,_,h⟩ := error_estimate F 0
  have he : Integrable (Function.uncurry (dilation s (error F s H)))
      ((volume.restrict A).prod volume) := by
    simpa only [pow_zero,mul_one] using! (h s hs H hH A hA).1
  refine (he.add (target_integrable F hs hA)).congr (ae_of_all _ fun q => ?_)
  simp only [Function.uncurry,Pi.add_apply,dilation,error,Pi.sub_apply,mul_sub,sub_add_cancel]

lemma synthesis_eq (hi : Integrable (Function.uncurry (dilation s W))
    ((volume.restrict A).prod volume)) (x : R3) :
    synthesis s W A x = ∫ r in A, angular (dilation s W r) x := by
  let f (r : ℝ) (p : R3) := dilation s W r p * Real.cos ⟪p,x⟫_ℝ
  have hf : Integrable (Function.uncurry f) ((volume.restrict A).prod volume) :=
    hi.mul_bdd (show Continuous (fun q : ℝ × R3 => Real.cos ⟪q.2,x⟫_ℝ) by
      fun_prop).aestronglyMeasurable (ae_of_all _ fun _ => Real.abs_cos_le_one _)
  unfold synthesis angular mixture
  simp_rw [← integral_mul_const]
  rw [integral_div,integral_integral_swap hf]

lemma extension_error (F : 𝓢(ℝ,ℝ)) (hs : s ∈ Icc (3/4:ℝ) (4/5)) (hH : 1 ≤ H)
    (hA : A ⊆ Ioi 1) :
    extension F s H A - limitKernel F s A = synthesis s (error F s H) A := by
  have hu := grid_integrable F hs hH hA
  have hv := target_integrable F hs hA
  have he : mixture s (grid F s H) A - mixture s (target F s) A =ᵐ[volume]
      mixture s (error F s H) A := by
    filter_upwards [hu.prod_left_ae,hv.prod_left_ae] with p hp hq
    simp only [Function.uncurry] at hp hq
    rw [Pi.sub_apply,mixture,mixture,← integral_sub hp hq]
    simp only [mixture,dilation,error,Pi.sub_apply,mul_sub]
  unfold extension limitKernel synthesis
  rw [← angular_sub (u := mixture s (grid F s H) A) (v := mixture s (target F s) A)
    hu.integral_prod_right hv.integral_prod_right]
  funext x
  rw [angular,angular]
  exact congrArg (· / (2*π)^3)
    (integral_congr_ae (he.mono fun p hp => congrArg (· * Real.cos ⟪p,x⟫_ℝ) hp))

lemma limit_smooth (F : 𝓢(ℝ,ℝ)) (hs : s ∈ Icc (3/4:ℝ) (4/5)) (hA : A ⊆ Ioi 1) :
    ContDiff ℝ ∞ (limitKernel F s A) := by
  refine smooth_angular (measurable_mixture s (measurable_target F s) A) fun n => ?_
  obtain ⟨_,_,h⟩ := target_estimate F n
  exact (h s hs A hA).2.1

lemma extension_smooth (F : 𝓢(ℝ,ℝ)) (hs : s ∈ Icc (3/4:ℝ) (4/5)) (hH : 1 ≤ H)
    (hA : A ⊆ Ioi 1) : ContDiff ℝ ∞ (extension F s H A) := by
  rw [← sub_add_cancel (extension F s H A) (limitKernel F s A),extension_error F hs hH hA]
  refine ContDiff.add ?_ (limit_smooth F hs hA)
  refine smooth_angular (measurable_mixture s (measurable_error F s H) A) fun n => ?_
  obtain ⟨_,_,h⟩ := error_estimate F n
  exact (h s hs H hH A hA).2.1

/-- Uniform on all intervals of rescaled lengths in `(1,∞)`, including
the interval extending to infinity for the low-frequency covariance. -/
theorem smooth_comparison (F : 𝓢(ℝ,ℝ)) (n : ℕ) :
    ∃ C > (0:ℝ), ∀ s ∈ Icc (3/4:ℝ) (4/5), ∀ H ≥ (1:ℝ), ∀ A ⊆ Ioi (1:ℝ), ∀ x : R3,
      ‖iteratedFDeriv ℝ n (extension F s H A - limitKernel F s A) x‖ ≤ C * H⁻¹^2 := by
  obtain ⟨C,hC,h⟩ := error_estimate F n
  have hc := derivativeCost_nonneg n
  refine ⟨derivativeCost n*C+1,by positivity,fun s hs H hH A hA x => ?_⟩
  rw [extension_error F hs hH hA]
  have hi (j : ℕ) : Integrable (fun p => |mixture s (error F s H) A p| * ‖p‖^j) := by
    obtain ⟨_,_,hj⟩ := error_estimate F j
    exact (hj s hs H hH A hA).2.1
  refine (angular_bound (measurable_mixture s (measurable_error F s H) A) hi n x).trans
    ((mul_le_mul_of_nonneg_left (h s hs H hH A hA).2.2 hc).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)

end
end ConformalQFT.Lattice.Shell
