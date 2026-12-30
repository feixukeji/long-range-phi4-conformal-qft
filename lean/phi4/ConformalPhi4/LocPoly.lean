/-
块上的局部四次多项式泛函 `∫_x {a₄ φ⁴ + a₂ φ² + ∑ a_{2,ν} φ ∂_ν φ + a₀} dy`：势 `V`、`Ṽ` 与抽取函数 `F_Q`、`F_R`。
给出复化后的下界（稳定性）与相对于四次项、调节子的上界。
-/
import ConformalPhi4.FieldSp

open Finset MeasureTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling JetN PolFun

/-! ### 逐点的不等式 -/

lemma quart_real {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    4 * a ^ 3 * b + 6 * a ^ 2 * b ^ 2 + 4 * a * b ^ 3 + b ^ 4 ≤ a ^ 4 / 4 + 265761 * b ^ 4 := by
  rcases le_total (40 * b) a with h | h
  · have h1 : b ≤ a / 40 := by linarith
    have e1 : a ^ 3 * b ≤ a ^ 3 * (a / 40) := mul_le_mul_of_nonneg_left h1 (by positivity)
    have e2 : a ^ 2 * b ^ 2 ≤ a ^ 2 * (a / 40) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb h1 2) (by positivity)
    have e3 : a * b ^ 3 ≤ a * (a / 40) ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb h1 3) ha
    have e4 : 0 ≤ b ^ 4 := by positivity
    have e5 : 0 ≤ a ^ 4 := by positivity
    nlinarith
  · have e1 : a ^ 3 * b ≤ (40 * b) ^ 3 * b := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h 3) hb
    have e2 : a ^ 2 * b ^ 2 ≤ (40 * b) ^ 2 * b ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h 2) (by positivity)
    have e3 : a * b ^ 3 ≤ (40 * b) * b ^ 3 := mul_le_mul_of_nonneg_right h (by positivity)
    have e5 : 0 ≤ a ^ 4 := by positivity
    nlinarith

lemma quart_cx (r : ℝ) (w : ℂ) : ‖((r : ℂ) + w) ^ 4 - (r : ℂ) ^ 4‖ ≤ r ^ 4 / 4 + 265761 * ‖w‖ ^ 4 := by
  have h1 : ((r : ℂ) + w) ^ 4 - (r : ℂ) ^ 4 = 4 * (r : ℂ) ^ 3 * w + 6 * (r : ℂ) ^ 2 * w ^ 2 + 4 * r * w ^ 3 + w ^ 4 := by
    ring
  have h2 := quart_real (abs_nonneg r) (norm_nonneg w)
  have h3 : |r| ^ 4 = r ^ 4 := by rw [← abs_pow]; exact abs_of_nonneg (by positivity)
  rw [h3] at h2
  rw [h1]
  refine le_trans ?_ h2
  refine (norm_add_le _ _).trans (add_le_add ((norm_add₃_le).trans (le_of_eq ?_)) (norm_pow _ _).le)
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]

lemma sq_cx (r : ℝ) (w : ℂ) : ‖(r : ℂ) + w‖ ^ 2 ≤ 2 * r ^ 2 + 2 * ‖w‖ ^ 2 := by
  have h1 := norm_add_le (r : ℂ) w
  rw [Complex.norm_real, Real.norm_eq_abs] at h1
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (|r| - ‖w‖), sq_abs r]

lemma sq_le_quart (r : ℝ) {η : ℝ} (hη : 0 < η) : r ^ 2 ≤ η * r ^ 4 + 1 / (4 * η) := by
  have h1 : 0 ≤ (2 * η * r ^ 2 - 1) ^ 2 := sq_nonneg _
  have h2 : η * r ^ 4 + 1 / (4 * η) - r ^ 2 = (2 * η * r ^ 2 - 1) ^ 2 / (4 * η) := by field_simp; ring
  have h3 : 0 ≤ (2 * η * r ^ 2 - 1) ^ 2 / (4 * η) := by positivity
  linarith

/-- 稳定性，逐点。 -/
lemma stab_pt {g g₀ A a2 a0 b r : ℝ} {w : ℂ} (hg₀ : 0 < g₀) (hg : g₀ ≤ g) (hgA : g ≤ A)
    (h2 : |a2| ≤ A) (h0 : |a0| ≤ A) (hw : ‖w‖ ≤ b) :
    g₀ / 2 * r ^ 4 - (265761 * A * b ^ 4 + 4 * A ^ 2 / g₀ + 2 * A * b ^ 2 + A) ≤
      ((g : ℂ) * ((r : ℂ) + w) ^ 4 + a2 * ((r : ℂ) + w) ^ 2 + a0).re := by
  have hb : 0 ≤ b := (norm_nonneg w).trans hw
  have hA : 0 ≤ A := (abs_nonneg _).trans h2
  have e1 : (g : ℂ) * ((r : ℂ) + w) ^ 4 + a2 * ((r : ℂ) + w) ^ 2 + a0 =
      ((g * r ^ 4 : ℝ) : ℂ) + (g * (((r : ℂ) + w) ^ 4 - (r : ℂ) ^ 4) + a2 * ((r : ℂ) + w) ^ 2 + a0) := by
    push_cast; ring
  rw [e1, Complex.add_re, Complex.ofReal_re]
  have e2 := Complex.abs_re_le_norm (g * (((r : ℂ) + w) ^ 4 - (r : ℂ) ^ 4) + a2 * ((r : ℂ) + w) ^ 2 + a0)
  have e3 := (abs_le.1 e2).1
  have e4 : ‖g * (((r : ℂ) + w) ^ 4 - (r : ℂ) ^ 4) + a2 * ((r : ℂ) + w) ^ 2 + a0‖ ≤
      g * (r ^ 4 / 4 + 265761 * b ^ 4) + A * (2 * r ^ 2 + 2 * b ^ 2) + A := by
    refine norm_add₃_le.trans (add_le_add_three ?_ ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hg₀.trans_le hg)]
      refine mul_le_mul_of_nonneg_left ((quart_cx r w).trans ?_) (hg₀.le.trans hg)
      have := pow_le_pow_left₀ (norm_nonneg w) hw 4
      linarith
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
      refine mul_le_mul h2 ((sq_cx r w).trans ?_) (by positivity) hA
      have := pow_le_pow_left₀ (norm_nonneg w) hw 2
      linarith
    · rw [Complex.norm_real, Real.norm_eq_abs]; exact h0
  have e5 : A * (2 * r ^ 2) ≤ g₀ / 4 * r ^ 4 + 4 * A ^ 2 / g₀ := by
    rcases hA.eq_or_lt with h | h
    · rw [← h]; simp; positivity
    · have := sq_le_quart r (η := g₀ / (8 * A)) (by positivity)
      have h3 := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 * A)
      have h4 : 2 * A * (g₀ / (8 * A) * r ^ 4 + 1 / (4 * (g₀ / (8 * A)))) = g₀ / 4 * r ^ 4 + 4 * A ^ 2 / g₀ := by
        field_simp; ring
      linarith
  have e6 : g * (265761 * b ^ 4) ≤ A * (265761 * b ^ 4) := mul_le_mul_of_nonneg_right hgA (by positivity)
  have e7 : 0 ≤ r ^ 4 := by positivity
  have e8 : g₀ * r ^ 4 ≤ g * r ^ 4 := mul_le_mul_of_nonneg_right hg e7
  nlinarith

/-- 局部多项式的上界，逐点。 -/
lemma upper_pt {a4 a2 a0 : ℝ} {a1 : Fin 3 → ℝ} {A4 A2 A1 A0 b P r η : ℝ} {w : ℂ} {u' : Fin 3 → ℂ}
    (h4 : |a4| ≤ A4) (h2 : |a2| ≤ A2) (h1 : ∀ ν, |a1 ν| ≤ A1) (h0 : |a0| ≤ A0) (hw : ‖w‖ ≤ b)
    (hu' : ∀ ν, ‖u' ν‖ ≤ P) (hη : 0 < η) :
    ‖(a4 : ℂ) * ((r : ℂ) + w) ^ 4 + a2 * ((r : ℂ) + w) ^ 2 +
      (a1 0 * (((r : ℂ) + w) * u' 0) + a1 1 * (((r : ℂ) + w) * u' 1) + a1 2 * (((r : ℂ) + w) * u' 2)) + a0‖ ≤
      8 * A4 * (r ^ 4 + b ^ 4) + (A2 + 3 * A1) * (2 * (η * r ^ 4 + 1 / (4 * η)) + 2 * b ^ 2) + 3 * A1 * P ^ 2 + A0 := by
  have hb : 0 ≤ b := (norm_nonneg w).trans hw
  have hP : 0 ≤ P := (norm_nonneg _).trans (hu' 0)
  have hA4 : 0 ≤ A4 := (abs_nonneg _).trans h4
  have hA2 : 0 ≤ A2 := (abs_nonneg _).trans h2
  have hA1 : 0 ≤ A1 := (abs_nonneg _).trans (h1 0)
  set u := (r : ℂ) + w with hu
  have e1 : ‖u‖ ^ 2 ≤ 2 * r ^ 2 + 2 * b ^ 2 := (sq_cx r w).trans (by
    have := pow_le_pow_left₀ (norm_nonneg w) hw 2; linarith)
  have e2 : ‖u‖ ^ 4 ≤ 8 * (r ^ 4 + b ^ 4) := by
    have h3 : ‖u‖ ^ 4 = (‖u‖ ^ 2) ^ 2 := by ring
    have h5 := pow_le_pow_left₀ (by positivity) e1 2
    rw [h3]; nlinarith [sq_nonneg (r ^ 2 - b ^ 2)]
  have e3 := sq_le_quart r hη
  have e4 : ‖u‖ ^ 2 ≤ 2 * (η * r ^ 4 + 1 / (4 * η)) + 2 * b ^ 2 := by linarith
  have e5 : ∀ ν, ‖(a1 ν : ℂ) * (u * u' ν)‖ ≤ A1 * (‖u‖ ^ 2 + P ^ 2) := fun ν => by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul (h1 ν) ?_ (by positivity) hA1
    have := mul_le_mul_of_nonneg_left (hu' ν) (norm_nonneg u)
    nlinarith [sq_nonneg (‖u‖ - P), sq_nonneg ‖u‖, sq_nonneg P]
  have e6 : ‖(a4 : ℂ) * u ^ 4‖ ≤ A4 * (8 * (r ^ 4 + b ^ 4)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    exact mul_le_mul h4 e2 (by positivity) hA4
  have e7 : ‖(a2 : ℂ) * u ^ 2‖ ≤ A2 * (2 * (η * r ^ 4 + 1 / (4 * η)) + 2 * b ^ 2) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    exact mul_le_mul h2 e4 (by positivity) hA2
  have e8 : ‖(a0 : ℂ)‖ ≤ A0 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact h0
  have e9 := (norm_add₃_le (a := (a1 0 : ℂ) * (u * u' 0)) (b := (a1 1 : ℂ) * (u * u' 1))
    (c := (a1 2 : ℂ) * (u * u' 2))).trans (add_le_add_three (e5 0) (e5 1) (e5 2))
  have e10 : A1 * ‖u‖ ^ 2 ≤ A1 * (2 * (η * r ^ 4 + 1 / (4 * η)) + 2 * b ^ 2) := mul_le_mul_of_nonneg_left e4 hA1
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add e6 e7)) e9)) e8).trans ?_)
  linarith

/-! ### 块上的形状 -/

/-- 被积多项式：`v 0, …, v 5` 是系数，`v 6` 是场，`v 7, v 8, v 9` 是导数。 -/
def ΦL (v : Fin 10 → ℂ) : ℂ :=
  v 0 * v 6 ^ 4 + v 1 * v 6 ^ 2 + (v 2 * (v 6 * v 7) + v 3 * (v 6 * v 8) + v 4 * (v 6 * v 9)) + v 5

lemma ΦL_pol : IsPol ΦL := by
  have p := fun i => IsPol.proj (ι := Fin 10) i
  exact (((((p 0).mul ((p 6).pow 4)).add ((p 1).mul ((p 6).pow 2))).add
    ((((p 2).mul ((p 6).mul (p 7))).add ((p 3).mul ((p 6).mul (p 8)))).add
      ((p 4).mul ((p 6).mul (p 9)))))).add (p 5)

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] {L : ℕ} {F : Fld 𝔽 L}

namespace FSp

variable (E : FSp F)

/-- 点 `y` 处的场值与导数。 -/
noncomputable def eL (x : Blk) (y : E3) (i : Fin 10) : 𝔽 →ₗ[ℝ] ℝ :=
  ![0, 0, 0, 0, 0, 0, E.evj x.lev y, E.dvj x.lev 0 y, E.dvj x.lev 1 y, E.dvj x.lev 2 y] i

lemma eL_meas (x : Blk) (i : Fin 10) : Measurable fun q : 𝔽 × E3 => E.eL x q.2 i q.1 := by
  fin_cases i
  all_goals first
    | exact measurable_const
    | exact E.evj_meas x.lev
    | exact E.dvj_meas x.lev _

lemma eL_le {x : Blk} {y : E3} (hy : y ∈ cb x) (i : Fin 10) (φ : 𝔽) : |E.eL x y i φ| ≤ E.h * F.p x φ := by
  have h0 : 0 ≤ E.h * F.p x φ := mul_nonneg E.h_pos.le (apply_nonneg _ _)
  fin_cases i
  all_goals first
    | (show |(0 : ℝ)| ≤ _; rw [abs_zero]; exact h0)
    | exact E.evj_le hy φ
    | exact E.dvj_le hy _ φ

/-- 块上的形状。 -/
noncomputable def locS (x : Blk) : Shape F {x} where
  α := E3
  m := volume.restrict (cb x)
  κ := fun _ => 1
  κm := measurable_const
  κi := integrable_const _
  κ0 := fun _ => zero_le_one
  ι := Fin 10
  Φ := ΦL
  pol := ΦL_pol
  e := E.eL x
  em := E.eL_meas x
  cE := E.h
  cE0 := E.h_pos.le
  e_le := by
    refine (ae_restrict_iff' (cb_meas x)).2 (Eventually.of_forall fun y hy i φ => ?_)
    rw [sum_singleton]; exact E.eL_le hy i φ

/-- 系数补零。 -/
def ext (a : Fin 6 → ℝ) : Fin 10 → ℝ := ![a 0, a 1, a 2, a 3, a 4, a 5, 0, 0, 0, 0]

lemma ext_le {a : Fin 6 → ℝ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, |a i| ≤ B) (i : Fin 10) : |ext a i| ≤ B := by
  fin_cases i
  all_goals first
    | exact h _
    | (show |(0 : ℝ)| ≤ B; rw [abs_zero]; exact hB)

lemma ext_sub_le {a a' : Fin 6 → ℝ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, |a i - a' i| ≤ B) (i : Fin 10) :
    |ext a i - ext a' i| ≤ B := by
  fin_cases i
  all_goals first
    | exact h _
    | (show |(0 : ℝ) - 0| ≤ B; rw [sub_zero, abs_zero]; exact hB)

/-- 块 `x` 上的局部泛函，系数 `a y = (a₄, a₂, a_{2,1}, a_{2,2}, a_{2,3}, a₀)`。 -/
noncomputable def loc (x : Blk) (a : E3 → Fin 6 → ℝ) (φ : 𝔽) : ℝ :=
  ∫ y in cb x, (a y 0 * E.evj x.lev y φ ^ 4 + a y 1 * E.evj x.lev y φ ^ 2 +
    (a y 2 * (E.evj x.lev y φ * E.dvj x.lev 0 y φ) + a y 3 * (E.evj x.lev y φ * E.dvj x.lev 1 y φ) +
      a y 4 * (E.evj x.lev y φ * E.dvj x.lev 2 y φ)) + a y 5)

/-- 可测、有界的系数。 -/
structure Coef (x : Blk) (a : E3 → Fin 6 → ℝ) (B : ℝ) : Prop where
  meas : ∀ i, Measurable fun y => a y i
  bd : ∀ y ∈ cb x, ∀ i, |a y i| ≤ B

variable {E} {x : Blk} {a a' : E3 → Fin 6 → ℝ} {B : ℝ}

lemma Coef.adm (h : Coef x a B) (hB : 0 ≤ B) : (E.locS x).Adm (fun y => ext (a y)) B where
  meas := fun i => by
    change Measurable fun y => ext (a y) i
    change Fin 10 at i
    fin_cases i
    all_goals first
      | exact h.meas _
      | exact measurable_const
  bd := (ae_restrict_iff' (cb_meas x)).2 (Eventually.of_forall fun y hy i => ext_le hB (h.bd y hy) i)

lemma Coef.mono {B' : ℝ} (h : Coef x a B) (hB : B ≤ B') : Coef x a B' :=
  ⟨h.meas, fun y hy i => (h.bd y hy i).trans hB⟩

/-- 复化。 -/
noncomputable def locC (E : FSp F) (x : Blk) (a : E3 → Fin 6 → ℝ) (φ f : 𝔽) (z : ℂ) : ℂ :=
  (E.locS x).Tc (fun y => ext (a y)) φ f z

lemma loc_eq (x : Blk) (a : E3 → Fin 6 → ℝ) (φ : 𝔽) :
    E.loc x a φ = (E.locS x).T (fun y => ext (a y)) φ := by
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  show _ = (1 : ℝ) * (ΦL fun i => ((ext (a y) i + E.eL x y i φ : ℝ) : ℂ)).re
  rw [one_mul]
  beta_reduce
  refine (Complex.ofReal_re _).symm.trans (congrArg Complex.re ?_)
  simp only [ΦL]
  simp only [ext, eL, Matrix.cons_val, LinearMap.zero_apply, add_zero, zero_add]
  push_cast; ring

/-- 复化后的被积函数。 -/
lemma locC_eq (x : Blk) (a : E3 → Fin 6 → ℝ) (φ f : 𝔽) (z : ℂ) : E.locC x a φ f z =
    ∫ y in cb x, ((a y 0 : ℂ) * (((E.evj x.lev y φ : ℝ) : ℂ) + z * (E.evj x.lev y f : ℝ)) ^ 4 +
      a y 1 * (((E.evj x.lev y φ : ℝ) : ℂ) + z * (E.evj x.lev y f : ℝ)) ^ 2 +
      (a y 2 * ((((E.evj x.lev y φ : ℝ) : ℂ) + z * (E.evj x.lev y f : ℝ)) *
          (((E.dvj x.lev 0 y φ : ℝ) : ℂ) + z * (E.dvj x.lev 0 y f : ℝ))) +
        a y 3 * ((((E.evj x.lev y φ : ℝ) : ℂ) + z * (E.evj x.lev y f : ℝ)) *
          (((E.dvj x.lev 1 y φ : ℝ) : ℂ) + z * (E.dvj x.lev 1 y f : ℝ))) +
        a y 4 * ((((E.evj x.lev y φ : ℝ) : ℂ) + z * (E.evj x.lev y f : ℝ)) *
          (((E.dvj x.lev 2 y φ : ℝ) : ℂ) + z * (E.dvj x.lev 2 y f : ℝ)))) + a y 5) := by
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  show ((1 : ℝ) : ℂ) * ΦL ((fun i => ((ext (a y) i + E.eL x y i φ : ℝ) : ℂ)) + z • fun i => ((E.eL x y i f : ℝ) : ℂ)) = _
  simp only [ΦL, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [ext, eL, Matrix.cons_val, LinearMap.zero_apply, add_zero, zero_add, Complex.ofReal_zero, mul_zero,
    Complex.ofReal_one, one_mul]

end FSp

end Flow

end ConformalPhi4
