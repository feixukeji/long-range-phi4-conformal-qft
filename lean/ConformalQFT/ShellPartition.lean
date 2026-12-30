import ConformalQFT.ShellMass
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Integrating the nonnegative shells over all positive lengths recovers
the inverse fractional symbol at every nonzero spectral value. -/
open MeasureTheory Set Filter Topology
open scoped Real
namespace ConformalQFT.Lattice.Shell
open ConformalPhi4
noncomputable section
set_option maxHeartbeats 1400000

variable {F : ℝ → ℝ} {s x η : ℝ}

lemma length_identity (hF : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    {b : ℝ} (hb : 0 < b) (u : ℝ) :
    (∫ ℓ in Ioi (0:ℝ), u * ℓ * (F (ℓ*b))^2) = u / b^2 := by
  have h := integral_comp_mul_right_Ioi (fun t => t * F t ^ 2) 0 hb
  rw [zero_mul,hF,smul_eq_mul,mul_one] at h
  rw [← show u/b * b⁻¹ = u/b^2 by ring,← h,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ℓ => ?_)
  field_simp

def integrand (F : ℝ → ℝ) (s x η ℓ : ℝ) := density s η * ℓ * slice F ℓ x η

lemma length_integral (hs : s ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioc (0:ℝ) 12)
    (hF : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1) (hη : 0 < η) :
    IntegrableOn (integrand F s x η) (Ioi 0) ∧
      (∫ ℓ in Ioi 0, integrand F s x η ℓ) = ∑' j, density s η / (radius x η j)^2 := by
  let f (j : ℤ) (ℓ : ℝ) := density s η * ℓ * (F (ℓ * radius x η j))^2
  have hd := density_pos hs hη
  have he (j : ℤ) : (∫ ℓ in Ioi 0, f j ℓ) = density s η / (radius x η j)^2 :=
    length_identity hF (radius_pos x hη j) _
  have hp (j : ℤ) : 0 < density s η / (radius x η j)^2 :=
    div_pos hd (sq_pos_of_pos (radius_pos x hη j))
  have hi (j : ℤ) : IntegrableOn (f j) (Ioi 0) :=
    Integrable.of_integral_ne_zero ((hp j).trans_eq (he j).symm).ne'
  have hm := (period_mass s (Ioc_subset_Icc_self hx) hη).summable
  have hn : Summable (fun j => ∫ ℓ in Ioi 0, ‖f j ℓ‖) := by
    refine hm.congr fun j => (he j).symm.trans ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun ℓ hℓ => ?_
    exact (Real.norm_of_nonneg (mul_nonneg (mul_nonneg hd.le (le_of_lt hℓ)) (sq_nonneg _))).symm
  have hv := integral_tsum_of_summable_integral_norm hi hn
  simp only [he] at hv
  have heq (ℓ : ℝ) : integrand F s x η ℓ = ∑' j, f j ℓ := by
    rw [integrand,slice,← tsum_mul_left]
  have hsum := (hp 0).trans_le (hm.le_tsum 0 (fun j _ => (hp j).le))
  have h : (∫ ℓ in Ioi 0, integrand F s x η ℓ) = ∑' j, density s η / (radius x η j)^2 := by
    simp_rw [heq]
    exact hv.symm
  exact ⟨Integrable.of_integral_ne_zero (h.symm ▸ hsum.ne'),h⟩

lemma measurable_integrand (hF : Measurable F) (s x : ℝ) :
    Measurable (Function.uncurry (integrand F s x)) := by
  have hm : Measurable mass := by unfold mass; fun_prop
  have hd : Measurable (density s) := by unfold density; fun_prop
  refine ((hd.comp measurable_fst).mul measurable_snd).mul ?_
  refine Measurable.tsum fun j => ?_
  exact (hF.comp (measurable_snd.mul
    (show Measurable (fun p : ℝ × ℝ => radius x p.1 j) by unfold radius; fun_prop))).pow_const 2

theorem length_partition (hs : s ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioc (0:ℝ) 12)
    (hm : Measurable F) (hF : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1) :
    IntegrableOn (fun ℓ => band F s ℓ x / ℓ) (Ioi 0) ∧
      (∫ ℓ in Ioi (0:ℝ), band F s ℓ x / ℓ) = x^(-s) := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let f := integrand F s x
  have hi {η : ℝ} (hη : 0 < η) := length_integral hs hx hF hη
  obtain ⟨hK,hx'⟩ := mass_integral hs hx
  have hprod : Integrable (Function.uncurry f) (μ.prod μ) := by
    refine (integrable_prod_iff (measurable_integrand hm s x).aestronglyMeasurable).mpr
      ⟨ae_restrict_of_forall_mem measurableSet_Ioi fun η hη => (hi hη).1, ?_⟩
    refine hK.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun η hη => ?_)
    refine (hi hη).2.symm.trans (setIntegral_congr_fun measurableSet_Ioi fun ℓ hℓ => ?_)
    exact (Real.norm_of_nonneg (mul_nonneg
      (mul_nonneg (density_pos hs hη).le (le_of_lt hℓ)) (tsum_nonneg fun _ => sq_nonneg _))).symm
  have he (ℓ : ℝ) : band F s ℓ x / ℓ = ∫ η, f η ℓ ∂μ := by
    rw [band,← integral_div]
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    unfold f integrand
    by_cases h : ℓ = 0
    · simp [h]
    · field_simp
  constructor
  · exact hprod.integral_prod_right.congr (ae_of_all _ fun ℓ => (he ℓ).symm)
  · simp_rw [he]
    rw [← integral_integral_swap hprod,← hx']
    exact integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun η hη => (hi hη).2)

theorem decomposition (hs : s ∈ Ioo (0:ℝ) 1)
    (hm : Measurable F) (hF : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    (p : R3) (hp : 0 < symbol p) :
    (∀ ℓ, 0 ≤ multiplier F s ℓ p) ∧
    IntegrableOn (fun ℓ => multiplier F s ℓ p / ℓ) (Ioi 0) ∧
      (∫ ℓ in Ioi (0:ℝ), multiplier F s ℓ p / ℓ) = (symbol p)^(-s) :=
  ⟨fun _ => band_nonneg hs _ _ _, length_partition hs ⟨hp,(symbol_bounds p).2⟩ hm hF⟩

end
end ConformalQFT.Lattice.Shell
