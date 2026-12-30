import ConformalQFT.MeshMixed
import ConformalQFT.MeshKernels
import ConformalQFT.ShellBounds

/-! Mixed derivatives of length integrals. The stencil is fixed before
integrating and the spatial scale is kept separate from the shell length. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ConformalPhi4 Shell Filter
open scoped SchwartzMap ContDiff FourierTransform

variable {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))

include hs in
lemma mixed_continuous_right (d : ℝ) (c : Site → ℝ) {m n : ℕ}
    (a : Fin m → R3) (b : Fin n → R3) (x : R3) :
    Continuous (mixed m n a b (liftCov K d c) x) := by
  obtain ⟨E, hx⟩ := coeff_local hs d x
  have hdiff (w : Site) : Continuous (diff n b (fun v => Mesh.coeff K d v w)) := by
    have h := (contDiff_infty.mp (coeff_smooth K d w) n).continuous_iteratedFDeriv le_rfl
    exact h.eval continuous_const
  refine continuous_iff_continuousAt.mpr fun y => ?_
  obtain ⟨D, hy⟩ := coeff_local hs d y
  have he : mixed m n a b (liftCov K d c) x =ᶠ[nhds y]
      fun v => ∑ z ∈ E, ∑ w ∈ D, diff m a (fun u => Mesh.coeff K d u z) x *
        diff n b (fun u => Mesh.coeff K d u w) v * c (z-w) :=
    hy.eventually_nhds.mono fun _ hv => mixed_liftCov_sum hx hv c a b
  refine ContinuousAt.congr ?_ he.symm
  exact (continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun w _ =>
    (continuous_const.mul (hdiff w)).mul continuous_const).continuousAt

include hs in
lemma mixed_block {F : 𝓢(ℝ,ℝ)} (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    {s : ℝ} (h : s ∈ Ioo (3/4:ℝ) 1) (Δ L : ℝ) (k : ℕ)
    {A : Set ℝ} (hA : A ⊆ Ioi 0) (d : ℝ) {m n : ℕ}
    (a : Fin m → R3) (b : Fin n → R3) (x y : R3) :
    mixed m n a b (liftCov K d (block F s Δ L k A)) x y =
      (L^k)^(2*Δ) * ∫ ℓ in A, mixed m n a b (liftCov K d (kernel F s ℓ)) x y / ℓ := by
  obtain ⟨E, D, he⟩ := mixed_liftCov_finite hs d x y
  let w (z u : Site) := diff m a (fun t => Mesh.coeff K d t z) x *
    diff n b (fun t => Mesh.coeff K d t u) y
  let f (z u : Site) (ℓ : ℝ) := w z u * (kernel F s ℓ (z-u) / ℓ)
  have hi (z u : Site) : IntegrableOn (f z u) A :=
    Integrable.const_mul ((kernel_partition h F.continuous.measurable hn (z-u)).1.mono_set hA) _
  have hj (z : Site) : IntegrableOn (fun ℓ => ∑ u ∈ D, f z u ℓ) A :=
    integrable_finsetSum _ fun u _ => hi z u
  have hu (ℓ : ℝ) : mixed m n a b (liftCov K d (kernel F s ℓ)) x y / ℓ =
      ∑ z ∈ E, ∑ u ∈ D, f z u ℓ := by
    simp only [he, Finset.sum_div, f, w, mul_div_assoc]
  simp_rw [hu]
  rw [he, integral_finsetSum _ fun z _ => hj z, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [integral_finsetSum _ fun u _ => hi z u, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [block, show f z u = fun ℓ => w z u * (kernel F s ℓ (z-u) / ℓ) from rfl,
    integral_const_mul]
  exact mul_left_comm _ _ _

include hs hr in
lemma mixed_kernel_decay (F : 𝓢(ℝ,ℝ)) (m n : ℕ) (hm : m ≤ 10) (hn : n ≤ 10) :
    ∃ C > (0:ℝ), ∀ s ∈ Icc (3/4:ℝ) (4/5), ∀ ℓ ≥ (1:ℝ), ∀ H > (0:ℝ),
    ∀ a : Fin m → R3, ∀ b : Fin n → R3, (∀ i, ‖a i‖ ≤ 1) → (∀ i, ‖b i‖ ≤ 1) →
    ∀ x y : R3, |mixed m n a b (liftCov K H⁻¹ (kernel F s ℓ)) x y| ≤
      C * H^(m+n) * ℓ^(-(3-2*s+((m+n:ℕ):ℝ))) := by
  obtain ⟨C, hc, h⟩ := mixed_bound hs hr
  obtain ⟨M, hM, hspec⟩ := spectral_moments F (m+n)
  refine ⟨C*M, by positivity, fun s h₀ ℓ hℓ H hH a b ha hb x y => ?_⟩
  have h₁ : s ∈ Ioo (0:ℝ) 1 := ⟨by linarith [h₀.1], by linarith [h₀.2]⟩
  have hi := multiplier_integrable F h₁ (zero_lt_one.trans_le hℓ)
  have he (p : R3) : |multiplier F s ℓ p| * ‖(H⁻¹)⁻¹ • p‖^(m+n) =
      H^(m+n) * (multiplier F s ℓ p * ‖p‖^(m+n)) := by
    rw [abs_of_nonneg (show 0 ≤ multiplier F s ℓ p from band_nonneg h₁ _ _ _),
      inv_inv, norm_smul_of_nonneg hH.le, mul_pow, mul_left_comm]
  refine (h _ (inv_pos.mpr hH) _ hi m n hm hn a b ha hb x y).trans ?_
  simp_rw [he, integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hspec s h₀ ℓ hℓ).2
    (pow_nonneg hH.le _)) hc.le).trans_eq ?_
  rw [show -(3-2*s+((m+n:ℕ):ℝ)) = 2*s-3-((m+n:ℕ):ℝ) by ring]
  ring

include hs hr in
/-- At spacing one the frequency weight is bounded throughout the zone.
This comparison is valid down to arbitrarily small positive lengths. -/
lemma mixed_kernel_unit (F : 𝓢(ℝ,ℝ)) (m n : ℕ) (hm : m ≤ 10) (hn : n ≤ 10) :
    ∃ C > (0:ℝ), ∀ s ∈ Ioo (0:ℝ) 1, ∀ ℓ > (0:ℝ),
    ∀ a : Fin m → R3, ∀ b : Fin n → R3, (∀ i, ‖a i‖ ≤ 1) → (∀ i, ‖b i‖ ≤ 1) →
    ∀ x y : R3, |mixed m n a b (liftCov K 1 (kernel F s ℓ)) x y| ≤ C * kernel F s ℓ 0 := by
  obtain ⟨C, hc, h⟩ := mixed_bound hs hr
  obtain ⟨R, hR⟩ := zone_compact.isBounded.exists_norm_le
  let M := (|R|+1)^(m+n)
  have hM : 0 < M := by unfold M; positivity
  refine ⟨C*M*(2*Real.pi)^3, by positivity, fun s h₀ ℓ hℓ a b ha hb x y => ?_⟩
  have hi := multiplier_integrable F h₀ hℓ
  refine (h _ one_pos _ hi m n hm hn a b ha hb x y).trans ?_
  simp only [inv_one, one_smul, kernel, Shell.fourier, harmonic_zero, mul_one]
  have hu : (∫ p in zone, |multiplier F s ℓ p| * ‖p‖^(m+n)) ≤
      ∫ p in zone, M * multiplier F s ℓ p := by
    refine setIntegral_mono_on (IntegrableOn.mul_continuousOn (Integrable.abs hi)
      (by fun_prop) zone_compact) (Integrable.const_mul hi M) zone_compact.measurableSet ?_
    intro p hp
    have hv : 0 ≤ multiplier F s ℓ p := band_nonneg h₀ _ _ _
    rw [abs_of_nonneg hv, mul_comm M]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      ((hR p hp).trans ((le_abs_self R).trans (le_add_of_nonneg_right zero_le_one))) _) hv
  rw [integral_const_mul] at hu
  refine (mul_le_mul_of_nonneg_left hu hc.le).trans_eq ?_
  field_simp

end ConformalQFT.Lattice.Mesh
