import ConformalQFT.ShellMass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Cubic accuracy of the zero frequency branch and its scaled Euclidean radius. -/

open MeasureTheory Set ConformalPhi4
open scoped Real
namespace ConformalQFT.Lattice.Shell

private lemma cosine_remainder (t : ℝ) :
    0 ≤ t^2 - 2 * (1 - Real.cos t) ∧ t^2 - 2 * (1 - Real.cos t) ≤ t^4 := by
  refine ⟨by linarith [Real.one_sub_sq_div_two_le_cos (x := t)], ?_⟩
  rcases le_total |t| 1 with ht | ht
  · have h := le_of_abs_le (Real.cos_bound ht)
    rw [show |t|^4 = t^4 by rw [show 4 = 2*2 from rfl, pow_mul, sq_abs, ← pow_mul]] at h
    linarith [show 0 ≤ t^4 by positivity]
  · have h := pow_le_pow_right₀ ht (by decide : 2 ≤ 4)
    rw [sq_abs, show |t|^4 = t^4 by rw [show 4 = 2*2 from rfl, pow_mul, sq_abs, ← pow_mul]] at h
    linarith [Real.cos_le_one t]

private lemma symbol_remainder (p : R3) :
    0 ≤ ‖p‖^2 - symbol p ∧ ‖p‖^2 - symbol p ≤ 3 * ‖p‖^4 := by
  have he : ‖p‖^2 - symbol p = ∑ i, ((p i)^2 - 2 * (1 - Real.cos (p i))) := by
    rw [EuclideanSpace.norm_sq_eq, symbol, Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [he]
  refine ⟨Finset.sum_nonneg fun i _ => (cosine_remainder _).1, ?_⟩
  calc
    _ ≤ ∑ _ : Fin 3, ‖p‖^4 := by
      refine Finset.sum_le_sum fun i _ => (cosine_remainder _).2.trans ?_
      have h := pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le p i) 4
      simpa only [Real.norm_eq_abs, show 4 = 2*2 from rfl, pow_mul, sq_abs] using h
    _ = _ := by simp

private lemma angle_sq (p : R3) : 4 * angle (symbol p)^2 ≤ ‖p‖^2 := by
  have hθ : |angle (symbol p)| ≤ π := by
    unfold angle
    rw [abs_of_nonneg (Real.arccos_nonneg _)]
    exact Real.arccos_le_pi _
  have h := Real.cos_le_one_sub_mul_cos_sq hθ
  rw [cos_angle (symbol_bounds p)] at h
  have hπ : (1:ℝ)/8 ≤ 2/π^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_le_four, Real.pi_pos]
  linarith [mul_le_mul_of_nonneg_right hπ (sq_nonneg (angle (symbol p))),
    (symbol_remainder p).1]

private lemma frequency_remainder (p : R3) :
    |freq (symbol p) 0 ^ 2 - ‖p‖^2| ≤ 3 * ‖p‖^4 := by
  have ha := cosine_remainder (angle (symbol p))
  rw [cos_angle (symbol_bounds p)] at ha
  have hb : 16 * angle (symbol p)^4 ≤ ‖p‖^4 := by
    calc
      _ = (4 * angle (symbol p)^2)^2 := by ring
      _ ≤ (‖p‖^2)^2 := pow_le_pow_left₀ (by positivity) (angle_sq p) 2
      _ = _ := by ring
  obtain ⟨h₁,h₂⟩ := symbol_remainder p
  simp only [freq, Int.cast_zero, mul_zero, add_zero]
  rw [abs_le]
  constructor <;> linarith [ha.1, ha.2, show 0 ≤ ‖p‖^4 by positivity]

/-- The normalization `32 (1 - cos θ) = symbol p` makes the principal
frequency `4θ` agree with the continuum norm up to cubic order. -/
theorem angle_error : ∃ C > (0:ℝ), ∀ p ∈ zone, |freq (symbol p) 0 - ‖p‖| ≤ C * ‖p‖^3 := by
  refine ⟨3, by norm_num, fun p _ => ?_⟩
  by_cases hp : p = 0
  · subst p
    simp [freq, angle, symbol]
  have hn := norm_pos_iff.mpr hp
  have hf : 0 ≤ freq (symbol p) 0 := by
    simp only [freq, Int.cast_zero, mul_zero, add_zero]
    exact mul_nonneg (by norm_num) (Real.arccos_nonneg _)
  have h := frequency_remainder p
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hf hn.le)] at h
  apply le_of_mul_le_mul_right _ hn
  calc
    _ ≤ |freq (symbol p) 0 - ‖p‖| * (freq (symbol p) 0 + ‖p‖) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hf) (abs_nonneg _)
    _ ≤ 3 * ‖p‖^4 := by rw [mul_comm]; exact h
    _ = _ := by ring

private lemma radius_lipschitz (u v t : ℝ) :
    |Real.sqrt (u^2 + t^2) - Real.sqrt (v^2 + t^2)| ≤ |u-v| := by
  have he (x : ℝ) : ‖(⟨x,t⟩ : ℂ)‖ = Real.sqrt (x^2 + t^2) := by
    rw [Complex.norm_def, Complex.normSq_apply, sq, sq]
  have h := abs_norm_sub_norm_le (⟨u,t⟩ : ℂ) (⟨v,t⟩ : ℂ)
  have hd : (⟨u,t⟩ : ℂ) - ⟨v,t⟩ = ((u-v:ℝ) : ℂ) := by apply Complex.ext <;> simp
  rwa [he, he, hd, Complex.norm_real, Real.norm_eq_abs] at h

theorem scaled_angle_error : ∃ C > (0:ℝ), ∀ ℓ ≥ (1:ℝ), ∀ p ∈ zone, ∀ t : ℝ,
    |ℓ * radius (symbol p) (t/ℓ) 0 - Real.sqrt ((ℓ*‖p‖)^2 + t^2)| ≤
      C * ℓ⁻¹^2 * (ℓ*‖p‖)^3 := by
  obtain ⟨C,hC,h⟩ := angle_error
  refine ⟨C,hC,fun ℓ hℓ p hp t => ?_⟩
  have hl := zero_lt_one.trans_le hℓ
  have he : ℓ * radius (symbol p) (t/ℓ) 0 =
      Real.sqrt ((ℓ * freq (symbol p) 0)^2 + t^2) := by
    rw [radius, ← Real.sqrt_sq hl.le, ← Real.sqrt_mul (sq_nonneg ℓ)]
    simp only [Real.sqrt_sq hl.le]
    congr 1
    field_simp
  rw [he]
  refine (radius_lipschitz _ _ _).trans ?_
  rw [← mul_sub, abs_mul, abs_of_pos hl]
  refine (mul_le_mul_of_nonneg_left (h p hp) hl.le).trans_eq ?_
  field_simp

end ConformalQFT.Lattice.Shell
