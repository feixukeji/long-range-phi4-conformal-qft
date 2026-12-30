import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 定理 F 中临界开区间、裸参数和幅度门限的实数换算。 -/

namespace ConformalPhi4.Flow.FC

/-- 把流坐标内以 `gbar` 为中心的开区间拉回外部的裸耦合坐标。 -/
theorem scaled_critical_interval {ℓ e gbar d : ℝ}
    (hℓ : 0 < ℓ) (hd : 0 < d) (hgbar : d < gbar) :
    ∃ g₁ g₂ : ℝ, 0 < g₁ ∧ g₁ < g₂ ∧
      ∀ g ∈ Set.Ioo g₁ g₂, |ℓ ^ e * g - gbar| < d := by
  have hscale : 0 < ℓ ^ e := Real.rpow_pos_of_pos hℓ e
  refine ⟨(gbar - d) / ℓ ^ e, (gbar + d) / ℓ ^ e, div_pos (sub_pos.mpr hgbar) hscale,
    (div_lt_div_iff_of_pos_right hscale).mpr (by linarith), ?_⟩
  intro g hg
  have hlo := (div_lt_iff₀ hscale).mp hg.1
  have hhi := (lt_div_iff₀ hscale).mp hg.2
  rw [abs_lt]
  constructor <;> linarith [mul_comm g (ℓ ^ e)]

/-- 裸耦合中的紫外长度幂在单位变换中消去。适用于四次和二次耦合。 -/
theorem bare_scale_cancel {a ℓ : ℝ} (ha : 0 < a) (hℓ : 0 < ℓ) (p z : ℝ) :
    a ^ (-p) * z * (a * ℓ) ^ p = ℓ ^ p * z := by
  rw [Real.mul_rpow ha.le hℓ.le, Real.rpow_neg ha.le]
  calc
    (a ^ p)⁻¹ * z * (a ^ p * ℓ ^ p) = ((a ^ p)⁻¹ * a ^ p) * (ℓ ^ p * z) := by ring
    _ = ℓ ^ p * z := by rw [inv_mul_cancel₀ (Real.rpow_pos_of_pos ha p).ne', one_mul]

/-- 将单位坐标的质量缩回外部坐标。 -/
theorem bare_mass_scale_cancel {a ℓ : ℝ} (ha : 0 < a) (hℓ : 0 < ℓ) (p μ : ℝ) :
    (a ^ (-p) * (ℓ ^ (-p) * μ)) * (a * ℓ) ^ p = μ := by
  rw [bare_scale_cancel ha hℓ, Real.rpow_neg hℓ.le, ← mul_assoc,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos hℓ p).ne', one_mul]

/-- 若 (h=c\varepsilon^{-1/4})，则幅度的四次幂恰好补偿耦合中的一个 ε。 -/
theorem amplitude_fourth {ε : ℝ} (hε : 0 < ε) (a₀ c : ℝ) :
    (a₀ * (c * ε ^ (-(1 / 4) : ℝ))) ^ (4 : ℕ) * ε = a₀ ^ (4 : ℕ) * c ^ (4 : ℕ) := by
  have hpow : (ε ^ (-(1 / 4) : ℝ)) ^ (4 : ℕ) = ε⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]
    norm_num [Real.rpow_neg_one]
  rw [mul_pow, mul_pow, hpow]
  calc
    a₀ ^ 4 * (c ^ 4 * ε⁻¹) * ε = a₀ ^ 4 * c ^ 4 * (ε⁻¹ * ε) := by ring
    _ = a₀ ^ 4 * c ^ 4 := by rw [inv_mul_cancel₀ hε.ne', mul_one]

/-- `SM.hκ` 的幅度项可用与 ε 无关的数控制。 -/
theorem amplitude_cost {ε L a₀ c b₀ g₀ : ℝ} (hε : 0 < ε)
    (ha₀ : 0 < a₀) (hc : 0 < c) (hb₀ : 0 < b₀) (hg₀ : b₀ * ε / 2 ≤ g₀) :
    32 * L ^ (6 : ℕ) / ((a₀ * (c * ε ^ (-(1 / 4) : ℝ))) ^ (4 : ℕ) * g₀) ≤
      64 * L ^ (6 : ℕ) / (a₀ ^ (4 : ℕ) * c ^ (4 : ℕ) * b₀) := by
  let A := a₀ * (c * ε ^ (-(1 / 4) : ℝ))
  have hA : 0 < A := mul_pos ha₀ (mul_pos hc (Real.rpow_pos_of_pos hε _))
  have hden : 0 < A ^ (4 : ℕ) * (b₀ * ε / 2) := by positivity
  change 32 * L ^ (6 : ℕ) / (A ^ (4 : ℕ) * g₀) ≤ _
  calc
    _ ≤ 32 * L ^ (6 : ℕ) / (A ^ (4 : ℕ) * (b₀ * ε / 2)) :=
      div_le_div_of_nonneg_left (by positivity) hden
        (mul_le_mul_of_nonneg_left hg₀ (by positivity))
    _ = _ := by
      rw [show A ^ (4 : ℕ) * (b₀ * ε / 2) = (A ^ (4 : ℕ) * ε) * b₀ / 2 by ring,
        amplitude_fourth hε a₀ c, div_div_eq_mul_div]
      ring

/-- 盒中的 Wick 耦合给出普通幂系数的一致界，以及幅度吸收所用的系数比。 -/
theorem wick_coefficient_bounds {ε gbar g μ c bmin bmax C : ℝ}
    (hε : 0 < ε) (hbmin : 0 < bmin) (hbarlo : bmin * ε ≤ gbar)
    (hbarhi : gbar ≤ bmax * ε) (hg : |g - gbar| ≤ gbar / 2)
    (hμ : |μ| ≤ ε) (hc : |c| ≤ C) :
    let G := 3 * bmax / 2
    let A := 1 + G * (1 + 6 * C + 3 * C ^ (2 : ℕ)) + C
    0 < gbar / 2 ∧ gbar / 2 ≤ g ∧ g ≤ A * ε ∧
      |μ - 6 * g * c| ≤ A * ε ∧ |3 * g * c ^ (2 : ℕ) - μ * c| ≤ A * ε ∧
      A * ε / (gbar / 2) ≤ 2 * A / bmin := by
  dsimp only
  let G := 3 * bmax / 2
  let A := 1 + G * (1 + 6 * C + 3 * C ^ (2 : ℕ)) + C
  change 0 < gbar / 2 ∧ gbar / 2 ≤ g ∧ g ≤ A * ε ∧ _ ≤ A * ε ∧
    _ ≤ A * ε ∧ A * ε / (gbar / 2) ≤ 2 * A / bmin
  have hbar : 0 < gbar := (mul_pos hbmin hε).trans_le hbarlo
  have hglo : gbar / 2 ≤ g := by linarith [(abs_le.mp hg).1]
  have hg0 : 0 ≤ g := by linarith
  have hG : 0 ≤ G := by
    have hbmax := pos_of_mul_pos_left (hbar.trans_le hbarhi) hε.le
    dsimp [G]
    positivity
  have hgG : g ≤ G * ε := by
    dsimp [G]
    linarith [(abs_le.mp hg).2]
  have hC : 0 ≤ C := (abs_nonneg c).trans hc
  have hsq : c ^ (2 : ℕ) ≤ C ^ (2 : ℕ) := by
    rw [← sq_abs c]
    exact pow_le_pow_left₀ (abs_nonneg c) hc 2
  have hgC : g * |c| ≤ (G * ε) * C := mul_le_mul hgG hc (abs_nonneg c) (by positivity)
  have hgsq : g * c ^ (2 : ℕ) ≤ (G * ε) * C ^ (2 : ℕ) :=
    mul_le_mul hgG hsq (sq_nonneg c) (by positivity)
  have hμC : |μ| * |c| ≤ ε * C := mul_le_mul hμ hc (abs_nonneg c) hε.le
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have b0 : G * ε ≤ A * ε := by
    rw [← sub_nonneg, show A * ε - G * ε = (1 + G * (6 * C + 3 * C ^ 2) + C) * ε by
      dsimp [A]
      ring]
    positivity
  have b2 : ε + 6 * (G * ε * C) ≤ A * ε := by
    rw [← sub_nonneg, show A * ε - (ε + 6 * (G * ε * C)) = (G * (1 + 3 * C ^ 2) + C) * ε by
      dsimp [A]
      ring]
    positivity
  have b4 : 3 * (G * ε * C ^ (2 : ℕ)) + ε * C ≤ A * ε := by
    rw [← sub_nonneg, show A * ε - (3 * (G * ε * C ^ 2) + ε * C) = (1 + G * (1 + 6 * C)) * ε by
      dsimp [A]
      ring]
    positivity
  refine ⟨by positivity, hglo, hgG.trans b0, ?_, ?_, ?_⟩
  · calc
      |μ - 6 * g * c| ≤ |μ| + 6 * (g * |c|) := by
        simpa [abs_mul, abs_of_nonneg hg0, mul_assoc] using abs_sub μ (6 * g * c)
      _ ≤ ε + 6 * (G * ε * C) := by linarith
      _ ≤ A * ε := b2
  · calc
      |3 * g * c ^ (2 : ℕ) - μ * c| ≤ 3 * (g * c ^ (2 : ℕ)) + |μ| * |c| := by
        simpa [abs_mul, abs_of_nonneg hg0, abs_of_nonneg (sq_nonneg c), mul_assoc] using
          abs_sub (3 * g * c ^ (2 : ℕ)) (μ * c)
      _ ≤ 3 * (G * ε * C ^ (2 : ℕ)) + ε * C := by linarith
      _ ≤ A * ε := b4
  · calc
      A * ε / (gbar / 2) ≤ A * ε / (bmin * ε / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = 2 * A / bmin := by field_simp

/-- C6 及 \(L^\varepsilon\le 2\) 给出与 \(L\) 无关的 \(\bar g/\varepsilon\) 界。 -/
theorem reference_coupling_bounds {L ε K a : ℝ} (hL : 1 < L) (hε : 0 < ε) (hK : 0 < K)
    (ha_lo : Real.log L / K ≤ a) (ha_hi : a ≤ K * Real.log L) (hLε : L ^ ε ≤ 2) :
    let gbar := (L ^ ε - 1) / (L ^ (2 * ε) * a)
    ε / (4 * K) ≤ gbar ∧ gbar ≤ 2 * K * ε := by
  let q := L ^ ε
  let ell := Real.log L
  have hL0 : 0 < L := zero_lt_one.trans hL
  have hell : 0 < ell := Real.log_pos hL
  have ha : 0 < a := (div_pos hell hK).trans_le ha_lo
  have hq : 0 < q := Real.rpow_pos_of_pos hL0 ε
  have hq1 : 1 ≤ q := Real.one_le_rpow hL.le hε.le
  have hq2 : q ≤ 2 := hLε
  have hlogq : Real.log q = ε * ell := by dsimp [q, ell]; rw [Real.log_rpow hL0]
  have hlo : ε * ell ≤ q - 1 := by
    have h := Real.add_one_le_exp (ε * ell)
    rw [← hlogq, Real.exp_log hq] at h
    linarith
  have hhi : q - 1 ≤ 2 * ε * ell := calc
    q - 1 = q * (1 - q⁻¹) := by rw [mul_sub, mul_one, mul_inv_cancel₀ hq.ne']
    _ ≤ q * Real.log q := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hq) hq.le
    _ ≤ 2 * ε * ell := by
      rw [hlogq, mul_assoc]
      exact mul_le_mul_of_nonneg_right hq2 (mul_nonneg hε.le hell.le)
  have hden : 0 < q ^ (2 : ℕ) * a := by positivity
  have hdenlo : ell / K ≤ q ^ (2 : ℕ) * a := ha_lo.trans
    (le_mul_of_one_le_left ha.le (one_le_pow₀ hq1))
  have hdenhi : q ^ (2 : ℕ) * a ≤ 4 * K * ell := by
    calc
      _ ≤ (2 : ℝ) ^ (2 : ℕ) * (K * ell) :=
        mul_le_mul (pow_le_pow_left₀ hq.le hq2 2) ha_hi ha.le (by positivity)
      _ = _ := by ring
  have hpow : L ^ (2 * ε) = q ^ (2 : ℕ) := by
    dsimp [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    push_cast
    rw [mul_comm]
  change ε / (4 * K) ≤ (q - 1) / (L ^ (2 * ε) * a) ∧ _ ≤ 2 * K * ε
  rw [hpow, le_div_iff₀ hden, div_le_iff₀ hden]
  constructor
  · calc
      _ ≤ ε / (4 * K) * (4 * K * ell) :=
        mul_le_mul_of_nonneg_left hdenhi (by positivity)
      _ = ε * ell := by field_simp
      _ ≤ _ := hlo
  · calc
      _ ≤ 2 * ε * ell := hhi
      _ = (2 * K * ε) * (ell / K) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hdenlo (by positivity)

/-- 为 `SMw` 的两个正项分别分配八分之一的预算。 -/
theorem exists_width_budget (A c₄ lam q ϱ L s₁ : ℝ)
    (hA : 0 ≤ A) (hc : 0 ≤ c₄) (hlam : 0 < lam) (hq : 0 ≤ q) :
    ∃ (η : ℝ) (mw : ℕ), 0 < η ∧ 1 ≤ mw ∧ s₁ ≤ (mw : ℝ) ∧
      2 * A * c₄ * (2 * η / lam + (2 * η * q / lam + (mw : ℝ)⁻¹ ^ 4 * ϱ ^ 4) * L ^ 6) ≤ 1 / 4 := by
  let C := 2 * A * c₄
  let P := C * (2 / lam + 2 * q / lam * L ^ 6)
  let Q := C * ϱ ^ 4 * L ^ 6
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  let η := (8 * (1 + P))⁻¹
  have hd : 0 < 8 * (1 + P) := by positivity
  have hη : 0 < η := inv_pos.mpr hd
  obtain ⟨mw, hmw⟩ := exists_nat_ge (max s₁ (max 1 (8 * Q)))
  have hm1 : (1 : ℝ) ≤ mw := ((le_max_left 1 (8 * Q)).trans (le_max_right s₁ _)).trans hmw
  have hm0 : (0 : ℝ) < mw := zero_lt_one.trans_le hm1
  have hs₁ : s₁ ≤ (mw : ℝ) := (le_max_left _ _).trans hmw
  have h8Q : 8 * Q ≤ (mw : ℝ) := ((le_max_right 1 (8 * Q)).trans (le_max_right s₁ _)).trans hmw
  refine ⟨η, mw, hη, by exact_mod_cast hm1, hs₁, ?_⟩
  have hb₁ : η * P ≤ 1 / 8 := by
    rw [show η * P = P / (8 * (1 + P)) by dsimp [η]; rw [div_eq_mul_inv, mul_comm],
      div_le_iff₀ hd]
    linarith
  have hb₂ : (mw : ℝ)⁻¹ ^ 4 * Q ≤ 1 / 8 := by
    rw [inv_pow, inv_mul_eq_div, div_le_iff₀ (pow_pos hm0 _)]
    have hm4 : (mw : ℝ) ≤ (mw : ℝ) ^ 4 := by
      simpa only [pow_one] using (pow_le_pow_right₀ hm1 (by decide : 1 ≤ 4))
    linarith
  change C * _ ≤ _
  have hsplit : C * (2 * η / lam + (2 * η * q / lam + (mw : ℝ)⁻¹ ^ 4 * ϱ ^ 4) * L ^ 6) =
      η * P + (mw : ℝ)⁻¹ ^ 4 * Q := by
    dsimp [P, Q]
    ring
  rw [hsplit]
  linarith

end ConformalPhi4.Flow.FC
