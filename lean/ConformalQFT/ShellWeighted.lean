import ConformalQFT.ShellError
import ConformalQFT.ShellBounds
import ConformalQFT.ShellCovariance

/-! Weighted frequency estimates in the variable `P = ℓ • p`, including
the continuum tail outside the dilated Brillouin zone. -/

namespace ConformalQFT.Lattice.Shell
open MeasureTheory ConformalPhi4 Set
open scoped SchwartzMap

noncomputable def scaledBand (F : ℝ → ℝ) (s ℓ : ℝ) (P : R3) :=
  zone.indicator (fun p => (ℓ^(2*s))⁻¹ * multiplier F s ℓ p) (ℓ⁻¹ • P)

lemma measurable_scaledBand {F : ℝ → ℝ} (hF : Measurable F) (s : ℝ) :
    Measurable (Function.uncurry (scaledBand F s)) := by
  have ht : Measurable (fun q : ℝ × R3 => q.1⁻¹ • q.2) := by fun_prop
  have hm := (measurable_frequency hF s).comp (measurable_fst.prodMk ht)
  exact (((measurable_fst.pow_const (2*s)).inv.mul hm).indicator
    (ht zone_compact.measurableSet))

lemma measurable_profile {F : ℝ → ℝ} (hF : Measurable F) (s : ℝ) :
    Measurable (profile F s) := by
  have hm : Measurable (fun q : ℝ × ℝ => flat s q.2 * F (radial q.1 q.2)^2) := by
    unfold flat radial
    fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi 0))).measurable

lemma profile_nonneg {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (F : ℝ → ℝ) (r : ℝ) :
    0 ≤ profile F s r :=
  setIntegral_nonneg measurableSet_Ioi fun _ ht => mul_nonneg (flat_pos hs ht).le (sq_nonneg _)

lemma norm_gt_of_outside_zone {ℓ : ℝ} (hl : 0 < ℓ) {P : R3} (hp : ℓ⁻¹ • P ∉ zone) :
    ℓ * Real.pi < ‖P‖ := by
  by_contra! h
  apply hp
  intro i
  rw [← Real.norm_eq_abs]
  refine (PiLp.norm_apply_le _ _).trans ?_
  rw [norm_smul_of_nonneg (inv_nonneg.mpr hl.le), inv_mul_le_iff₀ hl]
  exact h

/-- On the omitted part of frequency space, two extra decay powers
of the profile give the same scale error as inside the cube. -/
lemma scaledBand_error (F : 𝓢(ℝ,ℝ)) (m : ℕ) :
    ∃ C > (0:ℝ), ∀ s ∈ Icc (3/4:ℝ) (4/5), ∀ ℓ ≥ (1:ℝ), ∀ P : R3,
      |scaledBand F s ℓ P - profile F s ‖P‖| * (1+‖P‖)^m ≤ C * ℓ⁻¹^2 := by
  obtain ⟨A, ha, h⟩ := brill F m
  obtain ⟨B, hb, he⟩ := profile_decay F (m+2)
  refine ⟨A+B, by positivity, fun s hs ℓ hℓ P => ?_⟩
  have hl := zero_lt_one.trans_le hℓ
  by_cases hp : ℓ⁻¹ • P ∈ zone
  · rw [scaledBand, indicator_of_mem hp]
    have hi := h s hs ℓ hℓ _ hp
    rw [norm_smul_of_nonneg (inv_nonneg.mpr hl.le), mul_inv_cancel_left₀ hl.ne'] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb.le) (sq_nonneg _))
  · have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hn := profile_nonneg hs' F ‖P‖
    have hr : ℓ ≤ 1 + ‖P‖ := by
      have hh := le_mul_of_one_le_right hl.le (by linarith [Real.two_le_pi] : 1 ≤ Real.pi)
      exact (hh.trans (norm_gt_of_outside_zone hl hp).le).trans (le_add_of_nonneg_left zero_le_one)
    rw [scaledBand, indicator_of_notMem hp, zero_sub, abs_neg, abs_of_nonneg hn,
      inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    refine le_trans ?_ ((he s hs ‖P‖ (norm_nonneg _)).trans (le_add_of_nonneg_left ha.le))
    rw [pow_add, ← mul_assoc]
    gcongr

/-- In dimension three the four powers left after taking the moment
give a fixed integrable majorant, independent of the scale and exponent. -/
private lemma moment_bound (n : ℕ) :
    ∃ K > (0:ℝ), ∀ f : R3 → ℝ, Measurable f → ∀ A ≥ (0:ℝ),
      (∀ P, |f P| * (1+‖P‖)^(n+4) ≤ A) →
      Integrable (fun P => |f P| * ‖P‖^n) ∧ (∫ P, |f P| * ‖P‖^n) ≤ K * A := by
  let w (P : R3) := (1+‖P‖)^(-(4:ℝ))
  have hi : Integrable w := integrable_one_add_norm (by norm_num [R3])
  have hw : 0 ≤ ∫ P, w P := integral_nonneg fun P => by unfold w; positivity
  refine ⟨(∫ P, w P) + 1, by positivity, fun f hf A ha h => ?_⟩
  have hb (P : R3) : |f P| * ‖P‖^n ≤ w P * A := by
    unfold w
    rw [Real.rpow_neg (by positivity), Real.rpow_ofNat, mul_comm _ A, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity)]
    refine le_trans ?_ (h P)
    rw [pow_add, ← mul_assoc]
    gcongr
    exact le_add_of_nonneg_left zero_le_one
  have hd : Integrable (fun P => |f P| * ‖P‖^n) := by
    refine (hi.mul_const A).mono' (hf.abs.mul (measurable_norm.pow_const n)).aestronglyMeasurable
      (ae_of_all _ fun P => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hb P
  refine ⟨hd, (integral_mono hd (hi.mul_const A) hb).trans ?_⟩
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ha

theorem weighted_error (F : 𝓢(ℝ,ℝ)) (n : ℕ) :
    ∃ C > (0:ℝ), ∀ s ∈ Icc (3/4:ℝ) (4/5), ∀ ℓ ≥ (1:ℝ),
      let d := fun P : R3 => |scaledBand F s ℓ P - profile F s ‖P‖| * ‖P‖^n
      Integrable d ∧ (∫ P, d P) ≤ C * ℓ⁻¹^2 := by
  obtain ⟨A, ha, h⟩ := scaledBand_error F (n+4)
  obtain ⟨K, hk, he⟩ := moment_bound n
  refine ⟨K*A, by positivity, fun s hs ℓ hℓ => ?_⟩
  have hm : Measurable (scaledBand F s ℓ) :=
    (measurable_scaledBand F.continuous.measurable s).comp measurable_prodMk_left
  have hp : Measurable (fun P : R3 => profile F s ‖P‖) :=
    (measurable_profile F.continuous.measurable s).comp measurable_norm
  rw [mul_assoc K A]
  exact he _ (hm.sub hp) _ (mul_nonneg ha.le (sq_nonneg _)) (h s hs ℓ hℓ)

theorem weighted_profile (F : 𝓢(ℝ,ℝ)) (n : ℕ) :
    ∃ C > (0:ℝ), ∀ s ∈ Icc (3/4:ℝ) (4/5),
      let d := fun P : R3 => |profile F s ‖P‖| * ‖P‖^n
      Integrable d ∧ (∫ P, d P) ≤ C := by
  obtain ⟨A, ha, h⟩ := profile_decay F (n+4)
  obtain ⟨K, hk, he⟩ := moment_bound n
  refine ⟨K*A, by positivity, fun s hs => ?_⟩
  have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine he (fun P => profile F s ‖P‖)
    ((measurable_profile F.continuous.measurable s).comp measurable_norm) A ha.le fun P => ?_
  rw [abs_of_nonneg (profile_nonneg hs' F _)]
  exact h s hs _ (norm_nonneg _)

end ConformalQFT.Lattice.Shell
