import ConformalQFT.ShellWeighted
import ConformalQFT.ShellFourier
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Moment bounds for integrating a rescaled frequency band, with either a
finite upper endpoint or an infinite one. The integrals in this file use
the continuous frequency variable in the coordinates of the starting mesh. -/
open MeasureTheory Set Filter Topology
open scoped Real InnerProductSpace SchwartzMap ContDiff
namespace ConformalQFT.Lattice.Shell
open ConformalPhi4
noncomputable section
set_option maxHeartbeats 1600000

abbrev Bands := ℝ → R3 → ℝ

def dilation (s : ℝ) (W : Bands) (r : ℝ) (p : R3) := r^(2*s-1) * W r (r • p)
def mixture (s : ℝ) (W : Bands) (A : Set ℝ) (p : R3) :=
  ∫ r in A, dilation s W r p
def synthesis (s : ℝ) (W : Bands) (A : Set ℝ) := angular (mixture s W A)

variable {s C : ℝ} {n : ℕ} {W : Bands} {A : Set ℝ}

lemma measurable_dilation (s : ℝ) (h : Measurable (Function.uncurry W)) :
    Measurable (Function.uncurry (dilation s W)) :=
  (measurable_fst.pow_const (2*s-1)).mul
    (h.comp (measurable_fst.prodMk (measurable_fst.smul measurable_snd)))

lemma measurable_mixture (s : ℝ) (h : Measurable (Function.uncurry W)) (A : Set ℝ) :
    Measurable (mixture s W A) :=
  ((measurable_dilation s h).stronglyMeasurable.integral_prod_left'
    (μ := volume.restrict A)).measurable

lemma scale_moment {r : ℝ} (hr : 1 ≤ r) (hs : s ≤ 1) (hC : 0 ≤ C)
    (hm : Measurable (W r))
    (hi : Integrable (fun p => |W r p| * ‖p‖^n))
    (hb : (∫ p, |W r p| * ‖p‖^n) ≤ C) :
    let u := fun p => dilation s W r p * ‖p‖^n
    Integrable u ∧ (∫ p, ‖u p‖) ≤ C * r^(-2:ℝ) := by
  intro u
  have hr' := zero_lt_one.trans_le hr
  let f (p : R3) := |W r p| * ‖p‖^n
  have hpow : 0 < r^(2*s-1) := Real.rpow_pos_of_pos hr' _
  have he (p : R3) : ‖u p‖ = (r^(2*s-1) / r^n) * f (r • p) := by
    unfold u dilation f
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos hpow,
      abs_of_nonneg (pow_nonneg (norm_nonneg _) _),norm_smul_of_nonneg hr'.le,mul_pow]
    field_simp
  have hi' : Integrable (fun p => ‖u p‖) := by
    simp_rw [he]
    exact (hi.comp_smul hr'.ne').const_mul _
  have hm' : Measurable u := by unfold u dilation; fun_prop
  refine ⟨hi'.mono' hm'.aestronglyMeasurable (ae_of_all _ fun _ => le_rfl),?_⟩
  simp_rw [he]
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume f r (hR := hr'.le),
    show Module.finrank ℝ R3 = 3 by simp [R3],smul_eq_mul,← mul_assoc]
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ r^(2*s-1) / r^n * (r^3)⁻¹)).trans ?_
  rw [mul_comm C,← div_eq_mul_inv,← Real.rpow_natCast r n,← Real.rpow_natCast r 3,
    ← Real.rpow_sub hr',← Real.rpow_sub hr']
  apply mul_le_mul_of_nonneg_right _ hC
  apply Real.rpow_le_rpow_of_exponent_le hr
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma mixture_moment (hs : s ≤ 1) (hC : 0 ≤ C) (hA : A ⊆ Ioi 1)
    (hm : Measurable (Function.uncurry W))
    (hb : ∀ r ≥ (1:ℝ), Integrable (fun p => |W r p| * ‖p‖^n) ∧
      (∫ p, |W r p| * ‖p‖^n) ≤ C) :
    Integrable (fun q : ℝ × R3 => dilation s W q.1 q.2 * ‖q.2‖^n)
      ((volume.restrict A).prod volume) ∧
      Integrable (fun p => |mixture s W A p| * ‖p‖^n) ∧
      (∫ p, |mixture s W A p| * ‖p‖^n) ≤ C := by
  let f (q : ℝ × R3) := dilation s W q.1 q.2 * ‖q.2‖^n
  let μ := (volume : Measure ℝ).restrict A
  have hmeas : Measurable f := (measurable_dilation s hm).mul (measurable_snd.norm.pow_const n)
  have hm' (r) : Measurable (W r) := hm.comp measurable_prodMk_left
  have hr : ∀ᵐ r ∂μ, 1 ≤ r := by
    filter_upwards [ae_mono (Measure.restrict_mono hA (le_refl (volume : Measure ℝ)))
      (ae_restrict_mem measurableSet_Ioi)] with r h using le_of_lt h
  have hmajor : IntegrableOn (fun r : ℝ => C * r^(-2:ℝ)) (Ioi 1) :=
    Integrable.const_mul (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos) _
  have hle : ∀ᵐ r ∂μ, (∫ p, ‖f (r,p)‖) ≤ C*r^(-2:ℝ) :=
    hr.mono fun r h => (scale_moment h hs hC (hm' r) (hb r h).1 (hb r h).2).2
  have hi : Integrable f (μ.prod volume) := by
    refine (integrable_prod_iff hmeas.aestronglyMeasurable).mpr ⟨hr.mono fun r h =>
      (scale_moment h hs hC (hm' r) (hb r h).1 (hb r h).2).1,?_⟩
    refine (hmajor.mono_set hA).mono'
      hmeas.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_
    exact hle.mono fun r h => by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact h
  have he (p : R3) : |mixture s W A p| * ‖p‖^n = ‖∫ r, f (r,p) ∂μ‖ := by
    rw [mixture,show (fun r => f (r,p)) = (fun r => dilation s W r p * ‖p‖^n) from rfl,
      integral_mul_const,norm_mul,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _),
      Real.norm_eq_abs]
  simp_rw [he]
  refine ⟨hi,hi.integral_prod_right.norm,?_⟩
  refine (integral_mono hi.integral_prod_right.norm hi.integral_norm_prod_right
    (fun _ => norm_integral_le_integral_norm _)).trans ?_
  rw [← integral_prod_symm _ hi.norm,integral_prod _ hi.norm]
  refine (integral_mono_ae hi.integral_norm_prod_left (hmajor.mono_set hA) hle).trans ?_
  have hpos : ∀ᵐ r ∂volume.restrict (Ioi (1:ℝ)), 0 ≤ C * r^(-2:ℝ) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun r h =>
      mul_nonneg hC (Real.rpow_nonneg (zero_le_one.trans (le_of_lt h)) _)
  refine (setIntegral_mono_set hmajor hpos (ae_of_all _ fun _ => @hA _)).trans ?_
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) one_pos]
  norm_num

end
end ConformalQFT.Lattice.Shell
