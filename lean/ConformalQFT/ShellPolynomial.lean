import ConformalQFT.ShellFinite

/-! Exact finite Fourier inversion for a lattice shell. The cosine expansion
is used at fixed mass; only the intrinsic Fourier coefficients are integrated
over mass. -/

namespace ConformalQFT.Lattice.Shell

open MeasureTheory Set ConformalPhi4
open scoped Real FourierTransform SchwartzMap

private noncomputable def cosineSpace (N : ℕ) : Submodule ℝ (R3 → ℝ) :=
  Submodule.span ℝ (harmonic '' (cube N : Set Site))

private lemma cosine_mem {N : ℕ} {y : Site} (hy : y ∈ cube N) :
    harmonic y ∈ cosineSpace N :=
  Submodule.subset_span ⟨y, hy, rfl⟩

private lemma cosine_mono {n N : ℕ} (h : n ≤ N) : cosineSpace n ≤ cosineSpace N := by
  refine Submodule.span_mono (Set.image_mono ?_)
  intro y hy
  simp only [Finset.mem_coe, cube, Fintype.mem_piFinset, Finset.mem_Icc] at hy ⊢
  intro i
  specialize hy i
  omega

/-- At zero the two half-coefficients occur at the same site. -/
private lemma cosine_coeff (y z : Site) :
    fourier (harmonic y) z =
      (if z = y then 1/2 else 0) + (if z = -y then 1/2 else 0) := by
  have he (p : R3) : harmonic y p * harmonic z p =
      (harmonic (z-y) p + harmonic (z+y) p) / 2 := by
    simp only [harmonic, Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add,
      mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Real.cos_sub, Real.cos_add]
    ring
  have hi (w : Site) : IntegrableOn (harmonic w) zone :=
    (harmonic_continuous w).continuousOn.integrableOn_compact zone_compact
  unfold fourier
  simp_rw [he]
  rw [integral_div, integral_add (hi _) (hi _), integral_harmonic, integral_harmonic]
  simp only [sub_eq_zero, add_eq_zero_iff_eq_neg]
  split_ifs <;> field_simp <;> ring

private lemma cosine_inversion {N : ℕ} {f : R3 → ℝ} (hf : f ∈ cosineSpace N) (p : R3) :
    Continuous f ∧ f p = ∑ z ∈ cube N, fourier f z * harmonic z p := by
  have hi {g : R3 → ℝ} (hg : Continuous g) (z : Site) :
      IntegrableOn (fun x => g x * harmonic z x) zone :=
    (hg.mul (harmonic_continuous z)).continuousOn.integrableOn_compact zone_compact
  unfold cosineSpace at hf
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨y, hy, rfl⟩ := h
    change y ∈ cube N at hy
    have hn : -y ∈ cube N := by
      simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc, Pi.neg_apply] at hy ⊢
      intro i
      specialize hy i
      omega
    have he : harmonic (-y) p = harmonic y p := by
      simp only [harmonic, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib,
        Real.cos_neg]
    refine ⟨harmonic_continuous y, ?_⟩
    simp only [cosine_coeff, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', if_pos hy, if_pos hn, he]
    ring
  | zero => exact ⟨continuous_const, by simp [fourier]⟩
  | add f g _ _ hf hg =>
    have he (z : Site) : fourier (f+g) z = fourier f z + fourier g z := by
      simp only [fourier, Pi.add_apply, add_mul, integral_add (hi hf.1 z) (hi hg.1 z), add_div]
    refine ⟨hf.1.add hg.1, ?_⟩
    simp only [Pi.add_apply, he, add_mul, Finset.sum_add_distrib, hf.2, hg.2]
  | smul c f _ hf =>
    have he (z : Site) : fourier (c • f) z = c * fourier f z := by
      simp only [fourier, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, mul_div_assoc]
    refine ⟨continuous_const.mul hf.1, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, he, mul_assoc, ← Finset.mul_sum, hf.2]

private lemma cosine_step {n : ℕ} {f : R3 → ℝ} (hf : f ∈ cosineSpace n) :
    f * wave 1 ∈ cosineSpace (n+1) := by
  unfold cosineSpace at hf
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨y, hy, rfl⟩ := h
    change y ∈ cube n at hy
    have hn (i : Fin 3) : y+axis i ∈ cube (n+1) ∧ y-axis i ∈ cube (n+1) := by
      simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc, Pi.add_apply, Pi.sub_apply,
        axis, Pi.single_apply] at hy ⊢
      constructor <;> intro j <;> specialize hy j <;> split <;> omega
    have he : harmonic y * wave 1 = (13/16:ℝ) • harmonic y +
        (1/32:ℝ) • ∑ i, (harmonic (y+axis i) + harmonic (y-axis i)) := by
      funext p
      simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      rw [mul_comm, add_step]
    rw [he]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (cosine_mono (Nat.le_succ n) (cosine_mem hy)))
      (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
        Submodule.add_mem _ (cosine_mem (hn i).1) (cosine_mem (hn i).2)))
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add f g _ _ hf hg => rw [add_mul]; exact Submodule.add_mem _ hf hg
  | smul c f _ hf => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hf

private lemma wave_mem_cosineSpace (n : ℕ) : wave n ∈ cosineSpace n := by
  have h0 : (1 : R3 → ℝ) ∈ cosineSpace 0 := by
    rw [show (1 : R3 → ℝ) = harmonic 0 by ext p; simp]
    exact cosine_mem (Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr (by simp))
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [show wave 0 = 1 by ext p; simp [wave]]
    exact h0
  | one => simpa only [one_mul] using cosine_step h0
  | more n h₀ h₁ =>
    have he : wave (n+2) = (2:ℝ) • (wave (n+1) * wave 1) - wave n := by
      funext p
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, wave_recurrence, mul_assoc]
    rw [he]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (cosine_step h₁))
      (cosine_mono (by omega : n ≤ n+2) h₀)

private lemma slice_mem_cosineSpace {F : 𝓢(ℝ,ℝ)} {B : 𝓢(R4,ℝ)}
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : R4, 𝓕 (toC B) ((2*Real.pi)⁻¹ • p) = (F ‖p‖ : ℂ))
    {ℓ : ℝ} (hℓ : 0 < ℓ) {N : ℕ} (hN : ⌊ℓ/32⌋₊ ≤ N) (η : ℝ) :
    (fun p => slice F ℓ (symbol p) η) ∈ cosineSpace N := by
  obtain ⟨a, ha⟩ := slice_expansion hB hF hℓ η
  have hc (j : ℤ) (p : R3) : Real.cos ((j:ℝ) * angle (symbol p)) = wave j.natAbs p := by
    rw [wave, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rcases le_total 0 (j:ℝ) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, neg_mul, Real.cos_neg]
  have he : (fun p => slice F ℓ (symbol p) η) =
      ∑ j ∈ Finset.Icc (-(⌊ℓ/32⌋₊ : ℤ)) (⌊ℓ/32⌋₊ : ℤ), a j • wave j.natAbs := by
    funext p
    simp only [ha, hc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [he]
  refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
  rw [Finset.mem_Icc] at hj
  exact cosine_mono (by omega : j.natAbs ≤ N) (wave_mem_cosineSpace _)

theorem multiplier_polynomial {F : 𝓢(ℝ,ℝ)} {B : 𝓢(R4,ℝ)} (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : R4, 𝓕 (toC B) ((2*Real.pi)⁻¹ • p) = (F ‖p‖ : ℂ))
    {s ℓ : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hℓ : 0 < ℓ) {N : ℕ} (hN : ⌊ℓ/32⌋₊ ≤ N) (p : R3) :
    multiplier F s ℓ p = ∑ z ∈ cube N, kernel F s ℓ z * harmonic z p := by
  let S (η : ℝ) (x : R3) := sectionWeight F s ℓ x η
  have hS (η : ℝ) : S η ∈ cosineSpace N :=
    Submodule.smul_mem _ (density s η * ℓ^2) (slice_mem_cosineSpace hB hF hℓ hN η)
  have hc (z : Site) : IntegrableOn (fun η => fourier (S η) z) (Ioi 0) ∧
      (∫ η in Ioi 0, fourier (S η) z) = kernel F s ℓ z := by
    let G (x : R3) (η : ℝ) := sectionWeight F s ℓ x η * harmonic z x
    have hi : Integrable (Function.uncurry G)
        ((volume.restrict zone).prod (volume.restrict (Ioi 0))) :=
      (section_integrable F hs hℓ).mul_bdd
        ((harmonic_continuous z).comp continuous_fst).aestronglyMeasurable
        (ae_of_all _ fun _ => Real.abs_cos_le_one _)
    have he (x : R3) : multiplier F s ℓ x * harmonic z x = ∫ η in Ioi 0, G x η :=
      (integral_mul_const (harmonic z x) (sectionWeight F s ℓ x)).symm
    refine ⟨hi.integral_prod_right.div_const ((2*π)^3), ?_⟩
    unfold kernel fourier
    simp_rw [he]
    rw [integral_div, integral_integral_swap hi]
  change (∫ η in Ioi 0, S η p) = _
  calc
    _ = ∫ η in Ioi 0, ∑ z ∈ cube N, fourier (S η) z * harmonic z p :=
      integral_congr_ae (ae_of_all _ fun η => (cosine_inversion (hS η) p).2)
    _ = _ := by
      rw [integral_finsetSum _ fun z _ => (hc z).1.mul_const (harmonic z p)]
      exact Finset.sum_congr rfl fun z _ => by rw [integral_mul_const, (hc z).2]

end ConformalQFT.Lattice.Shell
