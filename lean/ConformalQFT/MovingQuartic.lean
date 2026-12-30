import ConformalQFT.MovingCenter
import ConformalPhi4.BMSBudget

/-! The error after linearizing the quartic update about the moving
center. The squared deviation is absorbed into the higher power of `x`;
the mesh error retains its separate factor `j`. -/

namespace ConformalQFT.Lattice.Moving
open Set Filter Topology ConformalPhi4 BMS

theorem quartic_budget {H C a₀ a₁ : ℝ} (hH : 1 ≤ H) (hC : 0 < C) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) :
    ∃ b₀ > (0:ℝ), ∀ {a b G x e j : ℝ}, a ∈ Icc a₀ a₁ → b ∈ Ioo 0 G → a*G ≤ 1/4 →
    x ∈ Ioo 0 G → x ≤ b₀ → x/H ≤ e → e ≤ H*x → j ∈ Icc (0:ℝ) 1 →
    ∀ {g g' : ℂ}, ‖g - (x:ℂ)‖ ≤ 2 * e^(3/2:ℝ) →
    ‖g' - ((↑(1+a*b):ℂ)*g - (a:ℂ)*g^2)‖ ≤ C * (x^rB + x^2*j) →
    let r := rate a b x
    ‖g' - (↑(x*r):ℂ) - (↑(1+a*b-2*a*x):ℂ)*(g - (x:ℂ))‖ ≤
      ((1-factor a b x)/128 + j/128) * (e*r)^(3/2:ℝ) := by
  have hH₀ := zero_lt_one.trans_le hH
  let D := ((3/4)/H)^(3/2:ℝ)
  have hD : 0 < D := by unfold D; positivity
  have hsmall : ∀ᶠ x : ℝ in 𝓝[>] 0,
      4*a₁*H^3 * x^(3:ℝ) ≤ C*x^rB ∧
      2*C*x^rB ≤ (a₀*D/512)*x^(3/2+1:ℝ) ∧
      C*x^(2:ℝ) ≤ (D/128)*x^(3/2:ℝ) :=
    (eventually_power_le _ hC (by norm_num [rB, ηB])).and
      ((eventually_power_le _ (by positivity) (by norm_num [rB, ηB])).and
        (eventually_power_le _ (by positivity) (by norm_num)))
  obtain ⟨b₀, hb₀, hbudget⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hsmall
  refine ⟨b₀, hb₀, ?_⟩
  intro a b G x e j ha hb hG hx hx₀ hlo hhi hj g g' hg hg' r
  have hp := ha₀.trans_le ha.1
  have hxp := hx.1
  have hep := (div_pos hxp hH₀).trans_le hlo
  have hj₀ := hj.1
  obtain ⟨hsq, hmain, hmesh⟩ := hbudget (show x ∈ Ioc 0 b₀ from ⟨hxp, hx₀⟩)
  rw [Real.rpow_ofNat] at hsq
  rw [Real.rpow_add_one hxp.ne'] at hmain
  rw [Real.rpow_two] at hmesh
  have hquad : ‖(a:ℂ) * (g - (x:ℂ))^2‖ ≤ C*x^rB := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.le, norm_pow]
    calc
      _ ≤ a₁ * (2 * e^(3/2:ℝ))^2 :=
        mul_le_mul ha.2 (pow_le_pow_left₀ (norm_nonneg _) hg 2) (sq_nonneg _) ha₁.le
      _ = 4*a₁*e^3 := by
        rw [mul_pow, ← Real.rpow_mul_natCast hep.le,
          show (3/2:ℝ) * ((2:ℕ):ℝ) = 3 by norm_num, Real.rpow_ofNat]
        ring
      _ ≤ 4*a₁*(H*x)^3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hep.le hhi 3) (by positivity)
      _ = 4*a₁*H^3*x^3 := by ring
      _ ≤ _ := hsq
  obtain ⟨hr, _, hgap⟩ := factor_gap hp hb hG hx
  have hgap' : a₀*x/4 ≤ 1-factor a b x :=
    le_trans (div_le_div_of_nonneg_right
      (mul_le_mul ha.1 (le_add_of_nonneg_left hb.1.le) hxp.le hp.le) (by norm_num)) hgap
  have hscale : D * x^(3/2:ℝ) ≤ (e*r)^(3/2:ℝ) := by
    unfold D
    rw [← Real.mul_rpow (by positivity) hxp.le]
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    rw [show 3/4/H*x = x/H*(3/4) by ring]
    exact mul_le_mul hlo hr.1 (by norm_num) hep.le
  have heq : g' - (↑(x*r):ℂ) - (↑(1+a*b-2*a*x):ℂ)*(g - (x:ℂ)) =
      (g' - ((↑(1+a*b):ℂ)*g - (a:ℂ)*g^2)) - (a:ℂ)*(g - (x:ℂ))^2 := by
    unfold r rate
    push_cast
    ring
  rw [heq]
  calc
    _ ≤ C*(x^rB + x^2*j) + C*x^rB := (norm_sub_le ..).trans (add_le_add hg' hquad)
    _ = 2*C*x^rB + C*x^2*j := by ring
    _ ≤ (a₀*D/512)*(x^(3/2:ℝ)*x) + (D/128)*x^(3/2:ℝ)*j :=
      add_le_add hmain (mul_le_mul_of_nonneg_right hmesh hj₀)
    _ = (a₀*x/4/128 + j/128) * (D*x^(3/2:ℝ)) := by ring
    _ ≤ (a₀*x/4/128 + j/128) * (e*r)^(3/2:ℝ) :=
      mul_le_mul_of_nonneg_left hscale (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (add_le_add (div_le_div_of_nonneg_right hgap' (by norm_num)) le_rfl)
      ((show 0 ≤ D*x^(3/2:ℝ) by positivity).trans hscale)

end ConformalQFT.Lattice.Moving
