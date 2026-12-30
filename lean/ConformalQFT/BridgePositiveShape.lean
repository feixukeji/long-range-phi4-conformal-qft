import ConformalQFT.ShellShape
import ConformalQFT.ShellReference

/-! The three-dimensional marginal of the given bump is an admissible
reference noise kernel. Its angular Fourier profile is exactly `F`. -/
namespace ConformalQFT.Lattice.Shell.Bridge
open MeasureTheory Set Filter Topology ConformalPhi4 Flow Flow.FC
open scoped ContDiff Real SchwartzMap FourierTransform InnerProductSpace
open Shape (pack pack_left pack_right pack_norm)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

variable {B : 𝓢(R4,ℝ)} {F : 𝓢(ℝ,ℝ)}

def marginal (B : 𝓢(R4,ℝ)) (x : R3) := ∫ y : ℝ, B (pack y x)

lemma smooth (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0) : ContDiff ℝ ∞ (marginal B) := by
  let g (x : R3) (y : ℝ) := B (pack (-y) x)
  have hg : ContDiff ℝ ∞ (Function.uncurry g) :=
    B.smooth'.comp (Shape.pack_smooth.comp (contDiff_snd.neg.prodMk contDiff_fst))
  have hk (x : R3) (y : ℝ) (_ : x ∈ (univ : Set R3))
      (hy : y ∉ Metric.closedBall (0:ℝ) (1/256)) : g x y = 0 := by
    rw [Metric.mem_closedBall,dist_zero_right,not_le] at hy
    exact hB _ (hy.le.trans (by simpa only [norm_neg] using pack_left (-y) x))
  have hi : LocallyIntegrable (fun _ : ℝ => (1:ℝ)) volume := continuous_const.locallyIntegrable
  have h := contDiffOn_convolution_right_with_param_comp (ContinuousLinearMap.mul ℝ ℝ)
    (v := fun _ : R3 => (0:ℝ)) (n := ⊤) contDiffOn_const isOpen_univ
    (isCompact_closedBall _ _) hk hi hg.contDiffOn
  rw [← contDiffOn_univ]
  have hm (r : ℝ) : (ContinuousLinearMap.mul ℝ ℝ) 1 r = r := one_mul r
  simpa only [convolution_def,g,zero_sub,neg_neg,hm] using! h

lemma marginal_ft (hF : ∀ p : R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ)) (p : R3) :
    (∫ x, Shape.wave ⟪x,p⟫_ℝ * (marginal B x : ℂ)) = (F ‖p‖ : ℂ) := by
  have hn : ‖pack 0 p‖ = ‖p‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),pack_norm,zero_pow (by decide),zero_add]
  have he := hF (pack 0 p)
  rw [hn,Shape.angular,← Shape.coord_preserving.integral_comp'] at he
  have he' : (∫ z, Shape.amplitude B p z) = (F ‖p‖ : ℂ) := by
    simpa only [Shape.amplitude,Shape.coord_apply,Shape.pack_inner,mul_zero,zero_add] using he
  rw [← he',Measure.volume_eq_prod ℝ R3,integral_prod_symm _ (Shape.amplitude_int B p)]
  simp only [marginal,Shape.amplitude,integral_const_mul,integral_complex_ofReal]

lemma reference_shape (hpos : ∀ x, 0 ≤ B x)
    (hrad : ∀ A : R4 ≃ₗᵢ[ℝ] R4, ∀ x, B (A x) = B x)
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ)) (h₀ : 0 < F 0) :
    ∃ (D : DCutoff) (t : ℝ → ℝ) (G : 𝓢(R3,ℝ)), UV.Shape D t ∧
      (∀ x, D.g x = G x) ∧ ∀ p : R3, 𝓕 (toC G) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ) := by
  have hz (x : R3) (hx : 1/4 ≤ ‖x‖) : marginal B x = 0 := by
    simp only [marginal,fun y => hB (pack y x) ((by linarith : 1/256 ≤ ‖x‖).trans
      (pack_right y x)),integral_zero]
  have hr (A : R3 ≃ₗᵢ[ℝ] R3) (x : R3) : marginal B (A x) = marginal B x := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have he : ‖pack y (A x)‖ = ‖pack y x‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),pack_norm,pack_norm,A.norm_map]
    exact ((congrArg B (Submodule.reflection_sub he)).symm.trans (hrad _ _)).symm
  have hc : HasCompactSupport (marginal B) :=
    HasCompactSupport.intro (isCompact_closedBall (0:R3) (1/4)) fun x hx =>
      hz x (le_of_not_ge (fun h => hx (mem_closedBall_zero_iff.mpr h)))
  let D : DCutoff := ⟨marginal B,smooth hB,fun _ => integral_nonneg fun _ => hpos _,hr,
    fun x hx => hz x (by linarith)⟩
  let G := hc.toSchwartzMap (smooth hB)
  have hg : 0 < ∫ x, G x := by
    have h := marginal_ft hF 0
    simp only [norm_zero,inner_zero_right,Shape.wave,neg_zero,Complex.ofReal_zero,zero_mul,
      Complex.exp_zero,one_mul,integral_complex_ofReal,Complex.ofReal_inj] at h
    exact h.trans_gt h₀
  obtain ⟨lo,hi,hl,ha⟩ := exists_noise_amplitude G (show ‖UV.axis‖ = 1 by simp [UV.axis]) hg
  have hu (ε : ℝ) (he : ε ∈ Ioc (0:ℝ) (1/5)) :=
    ha (3-2*((3-ε)/4)) (by constructor <;> linarith [he.1,he.2])
  let t (ε : ℝ) := if he : ε ∈ Ioc (0:ℝ) (1/5) then (hu ε he).choose else 1
  refine ⟨D,t,G,⟨?_,hz,lo,hl,hi,?_⟩,fun _ => rfl,
    fun p => (Shape.angular G p).trans (marginal_ft hF p)⟩
  · by_contra! h
    change ∀ x, G x = 0 at h
    simp [h] at hg
  intro ε he
  have ht : t ε ∈ Icc lo hi ∧ noiseWeight (t ε • G) UV.axis (3-2*((3-ε)/4)) = 1 := by
    unfold t
    rw [dif_pos he]
    exact (hu ε he).choose_spec
  exact ⟨ht.1,hl.trans_le ht.1.1,t ε • G,fun _ => rfl,ht.2⟩

end
end ConformalQFT.Lattice.Shell.Bridge
