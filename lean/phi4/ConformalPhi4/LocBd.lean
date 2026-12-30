/-
局部泛函的积分界，与多项式乘指数之差的一般引理。
-/
import ConformalPhi4.LocPoly

open Finset MeasureTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling JetN PolFun

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] {L : ℕ} {F : Fld 𝔽 L}

namespace FSp

variable {E : FSp F} {x : Blk} {a a' : E3 → Fin 6 → ℝ} {B : ℝ}

lemma quart_int (x : Blk) (φ : 𝔽) : Integrable (fun y => E.evj x.lev y φ ^ 4) (volume.restrict (cb x)) := by
  refine (integrable_const ((E.h * F.p x φ) ^ 4)).mono'
    (((E.evj_meas x.lev).comp (measurable_const.prodMk measurable_id)).pow_const 4).aestronglyMeasurable ?_
  refine (ae_restrict_iff' (cb_meas x)).2 (Eventually.of_forall fun y hy => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (E.evj_le hy φ) 4

lemma quart_eq (x : Blk) (φ : 𝔽) : ∫ y in cb x, E.evj x.lev y φ ^ 4 = E.h ^ 4 * E.q x φ := by
  rw [q, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ E.h_pos.ne', one_pow, one_mul]

lemma locC_int (ha : Coef x a B) (hB : 0 ≤ B) (φ f : 𝔽) (z : ℂ) :
    Integrable (fun y => ((a y 0 : ℂ) * (((E.evj x.lev y φ : ℝ) : ℂ) + z * (E.evj x.lev y f : ℝ)) ^ 4 +
      a y 1 * (((E.evj x.lev y φ : ℝ) : ℂ) + z * (E.evj x.lev y f : ℝ)) ^ 2 +
      (a y 2 * ((((E.evj x.lev y φ : ℝ) : ℂ) + z * (E.evj x.lev y f : ℝ)) *
          (((E.dvj x.lev 0 y φ : ℝ) : ℂ) + z * (E.dvj x.lev 0 y f : ℝ))) +
        a y 3 * ((((E.evj x.lev y φ : ℝ) : ℂ) + z * (E.evj x.lev y f : ℝ)) *
          (((E.dvj x.lev 1 y φ : ℝ) : ℂ) + z * (E.dvj x.lev 1 y f : ℝ))) +
        a y 4 * ((((E.evj x.lev y φ : ℝ) : ℂ) + z * (E.evj x.lev y f : ℝ)) *
          (((E.dvj x.lev 2 y φ : ℝ) : ℂ) + z * (E.dvj x.lev 2 y f : ℝ)))) + a y 5)) (volume.restrict (cb x)) := by
  have hA := ha.adm (E := E) hB
  have h1 := PI_int (m := (E.locS x).m) (κ := (E.locS x).κ) (E.locS x).pol (E.locS x).κi (E.locS x).κ0
    (v := (E.locS x).vc (fun y => ext (a y)) φ f z)
    (((E.locS x).vre_meas hA.meas φ).add (((E.locS x).ve_meas f).const_smul z)).aestronglyMeasurable
    (B := B + (E.locS x).cE * F.PX {x} φ + ‖z‖ * ((E.locS x).cE * F.PX {x} f)) (by
      filter_upwards [Shape.vre_bd hA hB φ, (E.locS x).ve_bd f] with y h1 h2
      refine (norm_add_le _ _).trans (add_le_add h1 ?_)
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
  refine h1.congr (Eventually.of_forall fun y => ?_)
  show ((1 : ℝ) : ℂ) * ΦL ((fun i => ((ext (a y) i + E.eL x y i φ : ℝ) : ℂ)) + z • fun i => ((E.eL x y i f : ℝ) : ℂ)) = _
  simp only [ΦL, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [ext, eL, Matrix.cons_val, LinearMap.zero_apply, add_zero, zero_add, Complex.ofReal_zero, mul_zero,
    Complex.ofReal_one, one_mul]

/-- `V(x) = ∫_x {g:φ⁴:_c + μ:φ²:_c}` 的系数，`c` 是 Wick 协方差在 0 处的值。 -/
def cV (g μ c : ℝ) : E3 → Fin 6 → ℝ := fun _ => ![g, μ - 6 * g * c, 0, 0, 0, 3 * g * c ^ 2 - μ * c]

lemma cV_coef {g μ c : ℝ} (hB : 0 ≤ B) (h1 : |g| ≤ B) (h2 : |μ - 6 * g * c| ≤ B)
    (h3 : |3 * g * c ^ 2 - μ * c| ≤ B) : Coef x (cV g μ c) B where
  meas := fun i => measurable_const
  bd := fun y _ i => by
    fin_cases i
    · exact h1
    · exact h2
    · show |(0 : ℝ)| ≤ B; rwa [abs_zero]
    · show |(0 : ℝ)| ≤ B; rwa [abs_zero]
    · show |(0 : ℝ)| ≤ B; rwa [abs_zero]
    · exact h3

/-- 稳定性常数。 -/
noncomputable def Cst (A g₀ h : ℝ) : ℝ :=
  265761 * A * (2 * h) ^ 4 + 4 * A ^ 2 / g₀ + 2 * A * (2 * h) ^ 2 + A

lemma wbd {y : E3} (hy : y ∈ cb x) {f : 𝔽} (hf : F.p x f ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ‖z * (E.evj x.lev y f : ℝ)‖ ≤ 2 * E.h := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 := (E.evj_le hy f).trans (mul_le_mul_of_nonneg_left hf E.h_pos.le)
  rw [mul_one] at h1
  exact mul_le_mul hz h1 (abs_nonneg _) (by norm_num)

/-- **稳定性。** -/
theorem stab {g μ c g₀ A : ℝ} (hg₀ : 0 < g₀) (hg : g₀ ≤ g) (hgA : g ≤ A)
    (h2 : |μ - 6 * g * c| ≤ A) (h0 : |3 * g * c ^ 2 - μ * c| ≤ A) {φ f : 𝔽} (hf : F.p x f ≤ 1) {z : ℂ}
    (hz : ‖z‖ ≤ 2) :
    g₀ / 2 * E.h ^ 4 * E.q x φ - Cst A g₀ E.h ≤ (E.locC x (cV g μ c) φ f z).re := by
  have hA : 0 ≤ A := (abs_nonneg _).trans h2
  have hco : Coef x (cV g μ c) A := cV_coef hA (by rw [abs_of_pos (hg₀.trans_le hg)]; exact hgA) h2 h0
  rw [locC_eq]
  have hint := locC_int (E := E) hco hA φ f z
  have h3 := (Complex.reCLM.integral_comp_comm hint)
  simp only [Complex.reCLM_apply] at h3
  rw [← h3]
  have h4 : g₀ / 2 * E.h ^ 4 * E.q x φ - Cst A g₀ E.h =
      ∫ y in cb x, (g₀ / 2 * E.evj x.lev y φ ^ 4 - Cst A g₀ E.h) := by
    rw [integral_sub ((quart_int x φ).const_mul _) (integrable_const _), integral_const_mul, quart_eq,
      integral_const]
    simp; ring
  rw [h4]
  refine integral_mono_ae (((quart_int x φ).const_mul _).sub (integrable_const _)) hint.re ?_
  refine (ae_restrict_iff' (cb_meas x)).2 (Eventually.of_forall fun y hy => ?_)
  have h5 := stab_pt (r := E.evj x.lev y φ) hg₀ hg hgA h2 h0 (wbd (E := E) hy hf hz)
  refine h5.trans (le_of_eq ?_)
  show _ = (_ : ℂ).re
  congr 1
  simp only [cV, Matrix.cons_val]
  push_cast; ring

/-- 上界中的常数。 -/
noncomputable def Cup (A4 A2 A1 A0 η h : ℝ) : ℝ :=
  8 * A4 * (2 * h) ^ 4 + (A2 + 3 * A1) * (1 / (2 * η) + 2 * (2 * h) ^ 2) + 3 * A1 * (8 * h ^ 2) + A0

/-- **相对上界。** -/
theorem upper {A4 A2 A1 A0 η : ℝ} (ha : Coef x a B) (hB : 0 ≤ B) (h4 : ∀ y ∈ cb x, |a y 0| ≤ A4)
    (h2 : ∀ y ∈ cb x, |a y 1| ≤ A2)
    (h1 : ∀ y ∈ cb x, |a y 2| ≤ A1 ∧ |a y 3| ≤ A1 ∧ |a y 4| ≤ A1) (h0 : ∀ y ∈ cb x, |a y 5| ≤ A0)
    (hη : 0 < η) {φ f : 𝔽} (hf : F.p x f ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ‖E.locC x a φ f z‖ ≤ (8 * A4 + 2 * (A2 + 3 * A1) * η) * E.h ^ 4 * E.q x φ +
      6 * A1 * E.h ^ 2 * F.p x φ ^ 2 + Cup A4 A2 A1 A0 η E.h := by
  have hh := E.h_pos
  obtain ⟨y₀, hy₀⟩ : ∃ y, y ∈ cb x := ⟨fun k => x.pos k, fun k => by constructor <;> linarith⟩
  have hA1 : 0 ≤ A1 := (abs_nonneg _).trans (h1 y₀ hy₀).1
  rw [locC_eq]
  have h5 : (8 * A4 + 2 * (A2 + 3 * A1) * η) * E.h ^ 4 * E.q x φ +
      6 * A1 * E.h ^ 2 * F.p x φ ^ 2 + Cup A4 A2 A1 A0 η E.h =
      ∫ y in cb x, ((8 * A4 + 2 * (A2 + 3 * A1) * η) * E.evj x.lev y φ ^ 4 +
        (6 * A1 * E.h ^ 2 * F.p x φ ^ 2 + Cup A4 A2 A1 A0 η E.h)) := by
    rw [integral_add ((quart_int x φ).const_mul _) (integrable_const _), integral_const_mul, quart_eq,
      integral_const]
    simp; ring
  rw [h5]
  refine norm_integral_le_of_norm_le (((quart_int x φ).const_mul _).add (integrable_const _)) ?_
  refine (ae_restrict_iff' (cb_meas x)).2 (Eventually.of_forall fun y hy => ?_)
  set P := E.h * F.p x φ + 2 * E.h with hP
  have hdv : ∀ ν, ‖((E.dvj x.lev ν y φ : ℝ) : ℂ) + z * (E.dvj x.lev ν y f : ℝ)‖ ≤ P := fun ν => by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Complex.norm_real, Real.norm_eq_abs]; exact E.dvj_le hy ν φ
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 := (E.dvj_le hy ν f).trans (mul_le_mul_of_nonneg_left hf E.h_pos.le)
      rw [mul_one] at h1
      exact mul_le_mul hz h1 (abs_nonneg _) (by norm_num)
  obtain ⟨e1, e2, e3⟩ := h1 y hy
  have h6 := upper_pt (r := E.evj x.lev y φ) (a1 := ![a y 2, a y 3, a y 4])
    (u' := fun ν => ((E.dvj x.lev ν y φ : ℝ) : ℂ) + z * (E.dvj x.lev ν y f : ℝ)) (h4 y hy) (h2 y hy)
    (fun ν => by fin_cases ν; exacts [e1, e2, e3]) (h0 y hy) (wbd (E := E) hy hf hz) hdv hη
  simp only [Matrix.cons_val] at h6
  refine h6.trans ?_
  have h7 : P ^ 2 ≤ 2 * E.h ^ 2 * F.p x φ ^ 2 + 8 * E.h ^ 2 := by
    rw [hP]; nlinarith [sq_nonneg (E.h * F.p x φ - 2 * E.h)]
  have h8 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 3 * A1)
  rw [Cup]
  have h9 : 2 * (1 / (4 * η)) = 1 / (2 * η) := by field_simp; ring
  rw [← h9]
  generalize 1 / (4 * η) = t
  linarith

/-- 对系数线性。 -/
lemma locC_sub (ha : Coef x a B) (ha' : Coef x a' B) (hB : 0 ≤ B) (φ f : 𝔽) (z : ℂ) :
    E.locC x a φ f z - E.locC x a' φ f z = E.locC x (fun y i => a y i - a' y i) φ f z := by
  rw [locC_eq, locC_eq, locC_eq, ← integral_sub (locC_int ha hB φ f z) (locC_int ha' hB φ f z)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  push_cast; ring

/-! ### 多个块 -/

/-- 块集上的量。 -/
noncomputable def QX (F : Fld 𝔽 L) (X : Finset Blk) (φ : 𝔽) : ℝ := ∑ x ∈ X, F.Q x φ

noncomputable def qX (E : FSp F) (X : Finset Blk) (φ : 𝔽) : ℝ := ∑ x ∈ X, E.q x φ

lemma QX_nonneg (X : Finset Blk) (φ : 𝔽) : 0 ≤ QX F X φ := sum_nonneg fun x _ => F.Q_nonneg x φ

lemma qX_nonneg (X : Finset Blk) (φ : 𝔽) : 0 ≤ E.qX X φ := sum_nonneg fun x _ => E.q_nonneg x φ

lemma prod_G_eq (X : Finset Blk) (φ : 𝔽) : ∏ x ∈ X, F.G x φ = Real.exp (QX F X φ) := by
  rw [QX, Real.exp_sum]; rfl

lemma one_add_sum_le {β : Type*} (s : Finset β) {f : β → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    have h1 := ih fun j hj => hf j (mem_insert_of_mem hj)
    have h2 := hf i (mem_insert_self _ _)
    have h3 : 0 ≤ ∑ j ∈ s, f j := sum_nonneg fun j hj => hf j (mem_insert_of_mem hj)
    nlinarith

lemma absorbX (hB : E.B2) (d : ℕ) {η : ℝ} (hη : 0 < η) (N : ℕ) : ∃ C, 1 ≤ C ∧ ∀ X : Finset Blk, X.card ≤ N →
    ∀ φ, (1 + F.PX X φ) ^ d ≤ C * Real.exp (η * (QX F X φ + E.qX X φ)) := by
  obtain ⟨C, hC, h⟩ := hB.absorb d hη
  refine ⟨(1 + C) ^ N, one_le_pow₀ (by linarith), fun X hX φ => ?_⟩
  have h1 : (1 + F.PX X φ) ^ d ≤ (∏ x ∈ X, (1 + F.p x φ)) ^ d :=
    pow_le_pow_left₀ (add_nonneg zero_le_one (F.PX_nonneg X φ))
      (one_add_sum_le X fun x _ => apply_nonneg _ _) d
  refine h1.trans ?_
  rw [← prod_pow]
  refine (prod_le_prod (fun x _ => pow_nonneg (by have : 0 ≤ F.p x φ := apply_nonneg _ _
                                                  linarith) d)
    fun x _ => (h x φ).trans (mul_le_mul_of_nonneg_right (by linarith : C ≤ 1 + C) (Real.exp_pos _).le)).trans ?_
  rw [prod_mul_distrib, prod_const, ← Real.exp_sum, ← mul_sum, sum_add_distrib]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hX) (Real.exp_pos _).le

end FSp

/-- **多项式乘指数之差**（数的不等式）。`P, P'` 是两个场的大小，`s` 控制它们之差，`D` 是数据之差。 -/
theorem master {A A' M M' : ℂ} {P P' s D C₁ C₂ C₀ ρ ρ' W W' : ℝ} {d : ℕ} (hP : 0 ≤ P) (hP' : 0 ≤ P') (hs : 0 ≤ s)
    (hD : 0 ≤ D) (hC₁ : 0 ≤ C₁) (hPP : P ≤ P' + s) (hPP' : P' ≤ P + s)
    (hM' : ‖M'‖ ≤ C₁ * (1 + P + P') ^ d) (hMM : ‖M - M'‖ ≤ C₁ * (1 + P + P') ^ d * D)
    (hAA : ‖A - A'‖ ≤ C₁ * (1 + P + P') ^ d * D) (hA : A.re ≤ C₀ - ρ) (hA' : A'.re ≤ C₀ - ρ')
    (hW : (1 + P) ^ (2 * d) ≤ C₂ * Real.exp ρ * W) (hW' : (1 + P') ^ (2 * d) ≤ C₂ * Real.exp ρ' * W') :
    ‖M * Complex.exp A - M' * Complex.exp A'‖ ≤
      (C₁ + C₁ ^ 2) * 2 ^ (2 * d) * Real.exp C₀ * C₂ * D * (1 + s) ^ (2 * d) * (W + W') := by
  set Y := 1 + P + P' with hY
  have hY1 : 1 ≤ Y := by rw [hY]; linarith
  have hYd : Y ^ d ≤ Y ^ (2 * d) := pow_le_pow_right₀ hY1 (by omega)
  have e0 : ‖Complex.exp A - Complex.exp A'‖ ≤ (Real.exp (C₀ - ρ) + Real.exp (C₀ - ρ')) * ‖A - A'‖ := by
    refine (cexp_sub_le (r := max (C₀ - ρ) (C₀ - ρ')) (hA.trans (le_max_left _ _))
      (hA'.trans (le_max_right _ _))).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rcases max_choice (C₀ - ρ) (C₀ - ρ') with h | h <;> rw [h]
    · exact le_add_of_nonneg_right (Real.exp_pos _).le
    · exact le_add_of_nonneg_left (Real.exp_pos _).le
  have e1 : M * Complex.exp A - M' * Complex.exp A' =
      (M - M') * Complex.exp A + M' * (Complex.exp A - Complex.exp A') := by ring
  have e2 : ‖Complex.exp A‖ ≤ Real.exp (C₀ - ρ) + Real.exp (C₀ - ρ') := by
    rw [Complex.norm_exp]
    exact (Real.exp_le_exp.2 hA).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  set R := Real.exp (C₀ - ρ) + Real.exp (C₀ - ρ') with hR
  have hR0 : 0 ≤ R := by positivity
  have e3 : ‖M * Complex.exp A - M' * Complex.exp A'‖ ≤ (C₁ + C₁ ^ 2) * Y ^ (2 * d) * D * R := by
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 : ‖M - M'‖ * ‖Complex.exp A‖ ≤ C₁ * Y ^ (2 * d) * D * R := by
      refine mul_le_mul (hMM.trans ?_) e2 (norm_nonneg _) (by positivity)
      gcongr
    have h2 : ‖M'‖ * ‖Complex.exp A - Complex.exp A'‖ ≤ C₁ ^ 2 * Y ^ (2 * d) * D * R := by
      calc _ ≤ (C₁ * Y ^ d) * (R * (C₁ * Y ^ d * D)) := by
            refine mul_le_mul hM' (e0.trans (mul_le_mul_of_nonneg_left hAA hR0)) (norm_nonneg _) (by positivity)
        _ = _ := by rw [two_mul, pow_add]; ring
    linarith
  refine e3.trans ?_
  have h3 : ∀ {p r w : ℝ}, 0 ≤ p → Y ≤ 2 * (1 + p) * (1 + s) → (1 + p) ^ (2 * d) ≤ C₂ * Real.exp r * w →
      Y ^ (2 * d) * Real.exp (C₀ - r) ≤ 2 ^ (2 * d) * Real.exp C₀ * C₂ * (1 + s) ^ (2 * d) * w := by
    intro p r w hp hYp hw
    calc Y ^ (2 * d) * Real.exp (C₀ - r) ≤ (2 * (1 + p) * (1 + s)) ^ (2 * d) * Real.exp (C₀ - r) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hYp _) (Real.exp_pos _).le
      _ = 2 ^ (2 * d) * (1 + s) ^ (2 * d) * Real.exp (C₀ - r) * (1 + p) ^ (2 * d) := by rw [mul_pow, mul_pow]; ring
      _ ≤ 2 ^ (2 * d) * (1 + s) ^ (2 * d) * Real.exp (C₀ - r) * (C₂ * Real.exp r * w) :=
          mul_le_mul_of_nonneg_left hw (by positivity)
      _ = 2 ^ (2 * d) * (1 + s) ^ (2 * d) * (Real.exp (C₀ - r) * Real.exp r) * C₂ * w := by ring
      _ = _ := by rw [← Real.exp_add, sub_add_cancel]; ring
  have h4 := h3 hP (by rw [hY]; nlinarith [mul_nonneg hP hs]) hW
  have h5 := h3 hP' (by rw [hY]; nlinarith [mul_nonneg hP' hs]) hW'
  calc (C₁ + C₁ ^ 2) * Y ^ (2 * d) * D * R = (C₁ + C₁ ^ 2) * D *
        (Y ^ (2 * d) * Real.exp (C₀ - ρ) + Y ^ (2 * d) * Real.exp (C₀ - ρ')) := by rw [hR]; ring
    _ ≤ (C₁ + C₁ ^ 2) * D * (2 ^ (2 * d) * Real.exp C₀ * C₂ * (1 + s) ^ (2 * d) * W +
        2 ^ (2 * d) * Real.exp C₀ * C₂ * (1 + s) ^ (2 * d) * W') :=
        mul_le_mul_of_nonneg_left (add_le_add h4 h5) (by positivity)
    _ = _ := by ring

end Flow

end ConformalPhi4
