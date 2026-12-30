import ConformalQFT.Definitions
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A compactly supported radial bump in four dimensions and its normalized
real Fourier profile in angular frequency. -/

namespace ConformalQFT.Lattice.Shell
open MeasureTheory ConformalPhi4 Set Filter Topology
open scoped SchwartzMap FourierTransform InnerProductSpace ComplexConjugate

abbrev R4 := EuclideanSpace ℝ (Fin 4)

noncomputable section

private lemma bump_exists : ∃ B : 𝓢(R4,ℝ),
    (∀ x, 0 ≤ B x) ∧ (∀ A : R4 ≃ₗᵢ[ℝ] R4, ∀ x, B (A x) = B x) ∧
    (∀ x, 1/256 ≤ ‖x‖ → B x = 0) ∧ 0 < ∫ x, B x := by
  let g : R4 → ℝ := fun x => Real.smoothTransition (1 - 65536 * ‖x‖^2)
  have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g :=
    Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ)))
  have hz (x : R4) (hx : 1/256 ≤ ‖x‖) : g x = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    nlinarith [sq_nonneg (‖x‖ - 1/256)]
  have hc : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_closedBall (0:R4) (1/256)) fun x hx => hz x ?_
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact hx.le
  have hn (x) : 0 ≤ g x := Real.smoothTransition.nonneg _
  have h₀ : g 0 = 1 := Real.smoothTransition.one_of_one_le (by simp)
  refine ⟨hc.toSchwartzMap hg, hn, ?_, hz, integral_pos_of_integrable_nonneg_nonzero
    hg.continuous (hg.continuous.integrable_of_hasCompactSupport hc) hn (h₀.trans_ne one_ne_zero)⟩
  intro A x
  change g (A x) = g x
  simp only [g, A.norm_map]

private lemma fourier_radial {B : 𝓢(R4,ℝ)}
    (hB : ∀ A : R4 ≃ₗᵢ[ℝ] R4, ∀ x, B (A x) = B x) {p q : R4} (hp : ‖p‖ = ‖q‖) :
    𝓕 (toC B) p = 𝓕 (toC B) q := by
  let A := (Submodule.span ℝ {p-q})ᗮ.reflection
  have ha : A p = q := Submodule.reflection_sub hp
  have h := Real.fourier_comp_linearIsometry A (toC B : R4 → ℂ) p
  have he : (toC B : R4 → ℂ) ∘ A = toC B := funext fun x => congrArg Complex.ofReal (hB A x)
  rw [he, ha] at h
  exact h

private lemma fourier_real {B : 𝓢(R4,ℝ)}
    (hB : ∀ A : R4 ≃ₗᵢ[ℝ] R4, ∀ x, B (A x) = B x) (p : R4) :
    ((𝓕 (toC B) p).re : ℂ) = 𝓕 (toC B) p := by
  apply Complex.conj_eq_iff_re.mp
  refine Eq.trans ?_ (fourier_radial hB (norm_neg p))
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq', ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, inner_neg_right,
    toC, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
    Complex.conj_ofReal, Complex.conj_I, map_neg, mul_neg, Complex.ofReal_neg, neg_mul]

/-- Restriction to the line `(2π)⁻¹ t e` preserves the Schwartz estimates.
The real part is the full transform since the bump is even. -/
private lemma axis_profile {B : 𝓢(R4,ℝ)}
    (hB : ∀ A : R4 ≃ₗᵢ[ℝ] R4, ∀ x, B (A x) = B x) (h₀ : 0 < ∫ x, B x) :
    ∃ F : 𝓢(ℝ,ℝ), (∀ p : R4, 𝓕 (toC B) ((2*Real.pi)⁻¹ • p) = (F ‖p‖ : ℂ)) ∧
      (∀ t : ℝ, F (-t) = F t) ∧ 0 < F 0 := by
  let e : R4 := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  let T : ℝ →L[ℝ] R4 :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight ((2*Real.pi)⁻¹ • e)
  have hT (t : ℝ) : T t = t • ((2*Real.pi)⁻¹ • e) := rfl
  have hnorm (t : ℝ) : ‖T t‖ = ‖t‖ * (2*Real.pi)⁻¹ := by
    rw [hT, norm_smul, norm_smul_of_nonneg (by positivity), he, mul_one]
  have hu : ∃ k : ℕ, ∃ C : ℝ, ∀ t, ‖t‖ ≤ C * (1 + ‖T t‖)^k := by
    refine ⟨1, 2*Real.pi, fun t => ?_⟩
    rw [pow_one, hnorm, mul_add, mul_one, mul_left_comm, mul_inv_cancel₀ (by positivity), mul_one]
    exact le_add_of_nonneg_left (by positivity)
  let G : 𝓢(ℝ,ℂ) := SchwartzMap.compCLM ℝ T.hasTemperateGrowth hu (𝓕 (toC B))
  let F : 𝓢(ℝ,ℝ) := SchwartzMap.postcompCLM Complex.reCLM G
  have hF (t : ℝ) : (F t : ℂ) = 𝓕 (toC B) (T t) := fourier_real hB _
  refine ⟨F, fun p => ?_, fun t => ?_, ?_⟩
  · rw [hF]
    apply fourier_radial hB
    rw [hnorm, norm_norm, norm_smul_of_nonneg (by positivity), mul_comm]
  · apply Complex.ofReal_injective
    rw [hF, hF]
    exact fourier_radial hB (by rw [map_neg, norm_neg])
  · have h : 𝓕 (toC B) 0 = Complex.ofReal (∫ x, B x) := by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq']
      simpa [toC] using (integral_complex_ofReal (μ := (volume : Measure R4)) (f := fun x => B x))
    have h0 := hF 0
    rw [T.map_zero, h, Complex.ofReal_inj] at h0
    exact h0.symm ▸ h₀

private lemma profile_mass_pos (F : 𝓢(ℝ,ℝ)) (h₀ : 0 < F 0) :
    0 < ∫ t in Ioi (0:ℝ), t * (F t)^2 := by
  let G := SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) F F
  have hi : IntegrableOn (fun t => t * (F t)^2) (Ioi (0:ℝ)) := by
    refine (G.integrable_pow_mul volume 1).integrableOn.congr_fun ?_ measurableSet_Ioi
    intro t ht
    change ‖t‖ ^ 1 * ‖F t * F t‖ = t * (F t)^2
    rw [pow_one, Real.norm_of_nonneg (le_of_lt ht), ← sq, Real.norm_of_nonneg (sq_nonneg _)]
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      mul_nonneg (le_of_lt ht) (sq_nonneg _)) hi).mpr ?_
  have ho : IsOpen ({t : ℝ | 0 < F t} ∩ Ioi 0) :=
    (isOpen_lt continuous_const F.continuous).inter isOpen_Ioi
  have hne : ({t : ℝ | 0 < F t} ∩ Ioi 0).Nonempty := by
    have h : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < F t :=
      F.continuous.continuousWithinAt.tendsto.eventually (lt_mem_nhds h₀)
    exact (h.and eventually_mem_nhdsWithin).exists
  refine (ho.measure_pos volume hne).trans_le (measure_mono fun t ht => ?_)
  exact ⟨(mul_pos (show 0 < t from ht.2) (pow_pos (show 0 < F t from ht.1) 2)).ne', ht.2⟩

/-- A four-dimensional radial cutoff with the normalization used in the
positive finite-range shell decomposition. -/
theorem profile_exists : ∃ (B : 𝓢(R4,ℝ)) (F : 𝓢(ℝ,ℝ)),
    (∀ x, 0 ≤ B x) ∧ (∀ A : R4 ≃ₗᵢ[ℝ] R4, ∀ x, B (A x) = B x) ∧ (∀ x, 1/256 ≤ ‖x‖ → B x = 0) ∧
    (∀ p : R4, 𝓕 (toC B) ((2*Real.pi)⁻¹ • p) = (F ‖p‖ : ℂ)) ∧
    (∀ x : ℝ, F (-x) = F x) ∧ 0 < F 0 ∧ (∫ t in Ioi (0:ℝ), t * (F t)^2) = 1 := by
  obtain ⟨B, hn, hr, hz, h₀⟩ := bump_exists
  obtain ⟨F, hf, he, hp⟩ := axis_profile hr h₀
  let M := ∫ t in Ioi (0:ℝ), t * (F t)^2
  have hM : 0 < M := profile_mass_pos F hp
  let c := (Real.sqrt M)⁻¹
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c • B, c • F, fun x => mul_nonneg hc.le (hn x), ?_, ?_, ?_, ?_, mul_pos hc hp, ?_⟩
  · intro A x
    rw [smul_apply, smul_apply, hr]
  · intro x hx
    rw [smul_apply, hz x hx, smul_zero]
  · intro p
    have h : toC (c • B) = c • toC B := map_smul (SchwartzMap.postcompCLM Complex.ofRealCLM) c B
    rw [h, FourierTransform.fourier_smul, smul_apply, smul_apply, hf,
      Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]
  · intro t
    rw [smul_apply, smul_apply, he]
  · have eq (t : ℝ) : t * ((c • F) t)^2 = c^2 * (t * (F t)^2) := by
      rw [smul_apply, smul_eq_mul, mul_pow, mul_left_comm]
    simp_rw [eq, integral_const_mul]
    change (Real.sqrt M)⁻¹ ^ 2 * M = 1
    rw [inv_pow, Real.sq_sqrt hM.le, inv_mul_cancel₀ hM.ne']

end
end ConformalQFT.Lattice.Shell
