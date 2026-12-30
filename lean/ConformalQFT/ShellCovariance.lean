import ConformalQFT.ShellPartition
import ConformalQFT.KineticRPResolvent

/-! Fourier coefficients of the shells. Integrability on length times
frequency is obtained from the exact length integral and the integrable
singularity of the full Gaussian covariance at zero momentum. -/
open MeasureTheory Set Filter Topology
open scoped Real
namespace ConformalQFT.Lattice.Shell
open ConformalPhi4
noncomputable section
set_option maxHeartbeats 1500000

variable {F : ℝ → ℝ} {s : ℝ}

def fourier (w : R3 → ℝ) (z : Site) :=
  (∫ p in zone, w p * harmonic z p) / (2*π)^3

def full (s : ℝ) := fourier (fun p => (symbol p)^(-s))
def kernel (F : ℝ → ℝ) (s ℓ : ℝ) := fourier (multiplier F s ℓ)

@[simp] lemma full_zero (s : ℝ) : full s 0 = variance s := by
  simp only [full,fourier,harmonic_zero,mul_one,variance]

lemma measurable_frequency (hF : Measurable F) (s : ℝ) :
    Measurable (Function.uncurry (multiplier F s)) := by
  have hm : Measurable (fun p : (ℝ × R3) × ℝ =>
      density s p.2 * p.1.1^2 * slice F p.1.1 (symbol p.1.2) p.2) := by
    have hd : Measurable (density s) := by unfold density mass; fun_prop
    refine ((hd.comp measurable_snd).mul (measurable_fst.fst.pow_const 2)).mul ?_
    refine Measurable.tsum fun j => ?_
    have hx := symbol_continuous.measurable
    exact (hF.comp (measurable_fst.fst.mul
      (show Measurable (fun p : (ℝ × R3) × ℝ => radius (symbol p.1.2) p.2 j) by
        unfold radius freq angle; fun_prop))).pow_const 2
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi 0))).measurable

lemma symbol_pos_ae : ∀ᵐ p ∂volume.restrict zone, 0 < symbol p := by
  filter_upwards [ae_restrict_mem zone_compact.measurableSet,
    ae_restrict_of_ae (volume.ae_ne (0:R3))] with p hp hne
  exact lt_of_lt_of_le (by positivity) (symbol_lower hp)

lemma joint_integrable (hs : s ∈ Ioo (3/4:ℝ) 1) (hm : Measurable F)
    (hF : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1) :
    Integrable (fun q : ℝ × R3 => multiplier F s q.1 q.2 / q.1)
      ((volume.restrict (Ioi 0)).prod (volume.restrict zone)) := by
  have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hs.1],hs.2⟩
  obtain ⟨_,_,_,_,hv⟩ := variance_bound
  refine (integrable_prod_iff' ((measurable_frequency hm s).div
    measurable_fst).aestronglyMeasurable).mpr ⟨?_,?_⟩
  · exact symbol_pos_ae.mono fun p hp => (decomposition hs' hm hF p hp).2.1
  · refine (hv s hs).2.1.congr (symbol_pos_ae.mono fun p hp => ?_)
    obtain ⟨hn,_,he⟩ := decomposition hs' hm hF p hp
    change (symbol p)^(-s) = ∫ ℓ in Ioi (0:ℝ), ‖multiplier F s ℓ p / ℓ‖
    rw [← he]
    exact setIntegral_congr_fun measurableSet_Ioi fun ℓ hℓ =>
      (Real.norm_of_nonneg (div_nonneg (hn ℓ) (le_of_lt hℓ))).symm

theorem kernel_partition (hs : s ∈ Ioo (3/4:ℝ) 1) (hm : Measurable F)
    (hF : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1) (z : Site) :
    IntegrableOn (fun ℓ => kernel F s ℓ z / ℓ) (Ioi 0) ∧
    (∫ ℓ in Ioi (0:ℝ), kernel F s ℓ z / ℓ) = full s z := by
  have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hs.1],hs.2⟩
  let f (ℓ : ℝ) (p : R3) := multiplier F s ℓ p / ℓ * harmonic z p
  have hi : Integrable (Function.uncurry f)
      ((volume.restrict (Ioi 0)).prod (volume.restrict zone)) :=
    (joint_integrable hs hm hF).mul_bdd
      ((harmonic_continuous z).comp continuous_snd).aestronglyMeasurable
      (ae_of_all _ fun _ => Real.abs_cos_le_one _)
  have he (ℓ : ℝ) : kernel F s ℓ z / ℓ = (∫ p in zone, f ℓ p) / (2*π)^3 := by
    rw [kernel,fourier,div_right_comm,← integral_div]
    simp_rw [f,div_mul_eq_mul_div]
  simp_rw [he]
  refine ⟨hi.integral_prod_left.div_const _,?_⟩
  rw [integral_div,integral_integral_swap hi,full,fourier]
  congr 1
  refine integral_congr_ae (symbol_pos_ae.mono fun p hp => ?_)
  simp only [f,integral_mul_const,(decomposition hs' hm hF p hp).2.2]

lemma even (w : R3 → ℝ) (z : Site) : fourier w (-z) = fourier w z := by
  simp only [fourier,harmonic,Pi.neg_apply,Int.cast_neg,mul_neg,
    Finset.sum_neg_distrib,Real.cos_neg]

lemma fourier_pos {w : R3 → ℝ} (hi : IntegrableOn w zone)
    (hw : ∀ p ∈ zone, 0 ≤ w p)
    {ι : Type} [Fintype ι] (x : ι → Site) (a : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, a i * a j * fourier w (x i - x j) := by
  let d (p : R3) (i) := ∑ k, p k * (x i k : ℝ)
  have he (p : R3) (i j : ι) : harmonic (x i - x j) p =
      Real.cos (d p i) * Real.cos (d p j) + Real.sin (d p i) * Real.sin (d p j) := by
    simp only [d,harmonic,Pi.sub_apply,Int.cast_sub,mul_sub,Finset.sum_sub_distrib,Real.cos_sub]
  simp only [fourier,← mul_div_assoc,← Finset.sum_div]
  refine div_nonneg (TimeResolvent.integrate
    (fun i j p => w p * harmonic (x i-x j) p) a (fun i j =>
      Integrable.mul_bdd hi (harmonic_continuous _).aestronglyMeasurable
        (ae_of_all _ fun _ => Real.abs_cos_le_one _)) ?_) (by positivity)
  refine ae_restrict_of_forall_mem zone_compact.measurableSet fun p hp => ?_
  refine le_trans (mul_nonneg (hw p hp) (add_nonneg
    (sq_nonneg (∑ i, a i * Real.cos (d p i))) (sq_nonneg (∑ i, a i * Real.sin (d p i))))) ?_
  apply le_of_eq
  simp only [sq,Finset.sum_mul_sum,← Finset.sum_add_distrib,he]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem kernel_positive_ae (hs : s ∈ Ioo (3/4:ℝ) 1) (hm : Measurable F)
    (hF : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1) :
    ∀ᵐ ℓ ∂volume.restrict (Ioi (0:ℝ)), ∀ (n : ℕ) (x : Fin n → Site) (a : Fin n → ℝ),
      0 ≤ ∑ i, ∑ j, a i * a j * kernel F s ℓ (x i - x j) := by
  have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hs.1],hs.2⟩
  filter_upwards [(joint_integrable hs hm hF).prod_right_ae,ae_restrict_mem measurableSet_Ioi]
    with ℓ hℓ hpos
  have hi : IntegrableOn (multiplier F s ℓ) zone := by
    simpa only [div_mul_cancel₀ _ (ne_of_gt (show 0 < ℓ from hpos))] using! hℓ.mul_const ℓ
  exact fun _ => fourier_pos hi (fun _ _ => band_nonneg hs' F ℓ _)

end
end ConformalQFT.Lattice.Shell
