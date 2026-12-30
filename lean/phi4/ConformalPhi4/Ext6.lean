/-
提取 `1`、`φ²`、`φ∂φ`、`φ⁴`（引理 9.7(b) 中 `p_X` 的构造）。

`Frame y`：块 `y` 处的常数场 `1`、线性场 `x_μ`，以及在 `y` 的一点求值、求导的泛函 `e`、`d_μ`。
给定偶的 `b` 与 `W`（`W(0) ≠ 0`），`pol = c₀ + c₂ e² + ∑ c_{2μ} e d_μ + c₄ e⁴` 由下列条件唯一确定：
`b - pol · W` 对 `1`、`(1,1)`、`(1,x_μ)`、`(1,1,1,1)` 的导数在 `φ = 0` 为零。
-/
import ConformalPhi4.Taylor6

open Finset MeasureTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling Step JetK JetN

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] {L : ℕ} {F : Fld 𝔽 L}

/-- 块 `y` 处的标架。 -/
structure Frame (F : Fld 𝔽 L) (y : Blk) where
  one : 𝔽
  ξ : Fin 3 → 𝔽
  e : 𝔽 →ₗ[ℝ] ℝ
  d : Fin 3 → 𝔽 →ₗ[ℝ] ℝ
  e_meas : Measurable e
  d_meas : ∀ ν, Measurable (d ν)
  e_le : ∀ φ, |e φ| ≤ F.p y φ
  d_le : ∀ ν φ, |d ν φ| ≤ F.p y φ
  e_one : e one = 1
  e_ξ : ∀ ν, e (ξ ν) = 0
  d_one : ∀ ν, d ν one = 0
  d_ξ : ∀ ν ν', d ν (ξ ν') = if ν = ν' then 1 else 0

namespace Fld

/-! ### 实的导数 -/

/-- 零点处沿 `v` 的 `j` 阶导数（实值）。 -/
noncomputable def Dr (j : ℕ) (a : 𝔽 → ℝ) (v : 𝔽) : ℝ := iteratedDeriv j (fun s : ℝ => a (s • v)) 0

/-- 实值的极化。 -/
noncomputable def Br (a : 𝔽 → ℝ) (u v : 𝔽) : ℝ := Dr 2 a (u + v) - Dr 2 a u - Dr 2 a v

variable {X : Finset Blk} {a b W : 𝔽 → ℝ} {y : Blk}

lemma Nice.lineR (ha : F.Nice X a) (v : 𝔽) : ContDiff ℝ nj fun s : ℝ => a (s • v) :=
  Complex.reCLM.contDiff.comp (JetK.smooth_iff.2 fun t => ha.line0 v t)

lemma iter_cast {g : ℝ → ℝ} : ∀ {n : ℕ}, ContDiff ℝ n g →
    iteratedDeriv n (fun s => ((g s : ℝ) : ℂ)) = fun s => ((iteratedDeriv n g s : ℝ) : ℂ)
  | 0, _ => by simp
  | n + 1, h => by
    have h1 : ContDiff ℝ n g := h.of_le (by exact_mod_cast Nat.le_succ n)
    rw [iteratedDeriv_succ, iter_cast h1]
    funext s
    have h2 := (h.differentiable_iteratedDeriv n (by exact_mod_cast Nat.lt_succ_self n)) s
    rw [iteratedDeriv_succ]
    exact h2.hasDerivAt.ofReal_comp.deriv

lemma Dj_eq (ha : F.Nice X a) {j : ℕ} (hj : j ≤ nj) (v : 𝔽) : Dj j a v = ((Dr j a v : ℝ) : ℂ) := by
  rw [Dj, iter_cast ((ha.lineR v).of_le (by exact_mod_cast hj))]; rfl

lemma Bq_eq (ha : F.Nice X a) (u v : 𝔽) : Bq a u v = ((Br a u v : ℝ) : ℂ) := by
  have h : 2 ≤ nj := by norm_num [nj]
  rw [Bq, Br, Dj_eq ha h, Dj_eq ha h, Dj_eq ha h]; push_cast; ring

lemma Dr_le (ha : F.Nice X a) {B : ℝ}
    (hB : ∀ f, (∀ x ∈ X, F.p x f ≤ 1) → J (fun s : ℝ => ((a (s • f) : ℝ) : ℂ)) 0 ≤ B) {j : ℕ} (hj : j ≤ nj)
    {v : 𝔽} {μ : ℝ} (hμ : 0 < μ) (hv : ∀ x ∈ X, F.p x v ≤ μ) :
    |Dr j a v| ≤ μ ^ j * (j.factorial * B) := by
  have h := Dj_le ha hB hj hμ hv
  rwa [Dj_eq ha hj, Complex.norm_real, Real.norm_eq_abs] at h

/-- `s^m g(s)` 在零点的导数。 -/
lemma iter_pow_mul {g : ℝ → ℝ} {n : ℕ} (hg : ContDiffAt ℝ n g 0) (m : ℕ) :
    iteratedDeriv n (fun s : ℝ => s ^ m * g s) 0 =
      if m ≤ n then (n.choose m : ℝ) * m.factorial * iteratedDeriv (n - m) g 0 else 0 := by
  have h1 : ContDiffAt ℝ n (fun s : ℝ => s ^ m) 0 := contDiffAt_id.pow m
  rw [iteratedDeriv_fun_mul h1 hg]
  simp only [iteratedDeriv_fun_pow_zero]
  split_ifs with h
  · rw [sum_eq_single_of_mem m (mem_range.2 (Nat.lt_succ_of_le h)) fun i _ hi => by
      rw [if_neg hi, Nat.cast_zero, mul_zero, zero_mul], if_pos rfl]
  · refine sum_eq_zero fun i hi => ?_
    have : i ≠ m := by have := mem_range.1 hi; omega
    rw [if_neg this, Nat.cast_zero, mul_zero, zero_mul]

/-- 多项式 `c₀ + κ s² + c₄ s⁴` 乘 `g` 的导数。 -/
lemma iter_poly {g : ℝ → ℝ} (hg : ContDiff ℝ nj g) (c₀ κ c₄ : ℝ) :
    iteratedDeriv 2 (fun s : ℝ => (c₀ + κ * s ^ 2 + c₄ * s ^ 4) * g s) 0 =
        c₀ * iteratedDeriv 2 g 0 + 2 * κ * g 0 ∧
      iteratedDeriv 4 (fun s : ℝ => (c₀ + κ * s ^ 2 + c₄ * s ^ 4) * g s) 0 =
        c₀ * iteratedDeriv 4 g 0 + 12 * κ * iteratedDeriv 2 g 0 + 24 * c₄ * g 0 := by
  have e : (fun s : ℝ => (c₀ + κ * s ^ 2 + c₄ * s ^ 4) * g s) =
      fun s => c₀ * g s + κ * (s ^ 2 * g s) + c₄ * (s ^ 4 * g s) := by funext s; ring
  have hp : ∀ m n : ℕ, n ≤ nj → ContDiffAt ℝ n (fun s : ℝ => s ^ m * g s) 0 := fun m n hn =>
    ((contDiff_id.pow m).mul (hg.of_le (by exact_mod_cast hn))).contDiffAt
  have key : ∀ n : ℕ, n ≤ nj → iteratedDeriv n (fun s : ℝ => (c₀ + κ * s ^ 2 + c₄ * s ^ 4) * g s) 0 =
      c₀ * iteratedDeriv n g 0 + κ * iteratedDeriv n (fun s : ℝ => s ^ 2 * g s) 0 +
        c₄ * iteratedDeriv n (fun s : ℝ => s ^ 4 * g s) 0 := fun n hn => by
    have h0 : ContDiffAt ℝ n g 0 := (hg.of_le (by exact_mod_cast hn)).contDiffAt
    rw [e, iteratedDeriv_fun_add ((contDiffAt_const.mul h0).add (contDiffAt_const.mul (hp 2 n hn)))
      (contDiffAt_const.mul (hp 4 n hn)), iteratedDeriv_fun_add (contDiffAt_const.mul h0)
      (contDiffAt_const.mul (hp 2 n hn)), iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
      iteratedDeriv_const_mul_field]
  have h2 : ContDiffAt ℝ (2 : ℕ) g 0 := (hg.of_le (by exact_mod_cast (show 2 ≤ nj by norm_num [nj]))).contDiffAt
  have h4 : ContDiffAt ℝ (4 : ℕ) g 0 := (hg.of_le (by exact_mod_cast (show 4 ≤ nj by norm_num [nj]))).contDiffAt
  constructor
  · rw [key 2 (by norm_num [nj]), iter_pow_mul h2, iter_pow_mul h2]
    norm_num [Nat.factorial]; ring
  · rw [key 4 (by norm_num [nj]), iter_pow_mul h4, iter_pow_mul h4]
    norm_num [Nat.factorial, Nat.choose]; ring

end Fld

open Fld

namespace Frame

variable {X : Finset Blk} {y : Blk} (Fr : Frame F y) (b W : 𝔽 → ℝ)

/-- 常数项的系数。 -/
noncomputable def c₀ (b W : 𝔽 → ℝ) : ℝ := b 0 / W 0

/-- `φ²` 的系数。 -/
noncomputable def c₂ : ℝ := (Dr 2 b Fr.one - c₀ b W * Dr 2 W Fr.one) / (2 * W 0)

/-- `φ ∂_μ φ` 的系数。 -/
noncomputable def cx (ν : Fin 3) : ℝ := (Br b Fr.one (Fr.ξ ν) - c₀ b W * Br W Fr.one (Fr.ξ ν)) / (2 * W 0)

/-- `φ⁴` 的系数。 -/
noncomputable def c₄ : ℝ :=
  (Dr 4 b Fr.one - c₀ b W * Dr 4 W Fr.one - 12 * Fr.c₂ b W * Dr 2 W Fr.one) / (24 * W 0)

/-- 提出的多项式 `p_X(φ)`。 -/
noncomputable def pol (φ : 𝔽) : ℝ :=
  c₀ b W + (Fr.c₂ b W * Fr.e φ ^ 2 + ∑ ν, Fr.cx b W ν * (Fr.e φ * Fr.d ν φ)) + Fr.c₄ b W * Fr.e φ ^ 4

/-- 减去 `p_X W` 之后的活动度。 -/
noncomputable def J6 (φ : 𝔽) : ℝ := b φ - Fr.pol b W φ * W φ

variable {Fr b W}

lemma pol_line (v : 𝔽) (s : ℝ) : Fr.pol b W (s • v) = c₀ b W +
    (Fr.c₂ b W * Fr.e v ^ 2 + ∑ ν, Fr.cx b W ν * (Fr.e v * Fr.d ν v)) * s ^ 2 +
      (Fr.c₄ b W * Fr.e v ^ 4) * s ^ 4 := by
  have h : ∑ ν, Fr.cx b W ν * (Fr.e (s • v) * Fr.d ν (s • v)) =
      (∑ ν, Fr.cx b W ν * (Fr.e v * Fr.d ν v)) * s ^ 2 := by
    rw [sum_mul]
    exact sum_congr rfl fun ν _ => by rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [pol, h, map_smul, smul_eq_mul]; ring

lemma nice_lin (hy : y ∈ X) {ℓ : 𝔽 →ₗ[ℝ] ℝ} (hm : Measurable ℓ) (hl : ∀ φ, |ℓ φ| ≤ F.p y φ) :
    F.Nice X ℓ where
  loc φ ψ h := by
    have h1 := hl (φ - ψ)
    rw [h y hy, map_sub] at h1
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h1)
  meas := hm
  sm φ T := by
    have e : (fun q : ℝ × ℝ => ((ℓ (φ + T q) : ℝ) : ℂ)) = fun q =>
        Complex.ofRealCLM (ℓ φ + LinearMap.toContinuousLinearMap (ℓ.comp T) q) := by
      funext q; rw [map_add]; rfl
    rw [e]
    exact Complex.ofRealCLM.contDiff.comp
      (contDiff_const.add (LinearMap.toContinuousLinearMap (ℓ.comp T)).contDiff)

lemma nice_e (hy : y ∈ X) : F.Nice X Fr.e := nice_lin hy Fr.e_meas Fr.e_le

lemma nice_d (hy : y ∈ X) (ν : Fin 3) : F.Nice X (Fr.d ν) := nice_lin hy (Fr.d_meas ν) (Fr.d_le ν)

lemma nice_pow {a : 𝔽 → ℝ} (ha : F.Nice X a) (n : ℕ) : F.Nice X fun φ => a φ ^ n := by
  induction n with
  | zero => simpa using nice_const X (1 : ℝ)
  | succ n ih => simpa only [pow_succ] using ih.mul ha

lemma nice_pol (hy : y ∈ X) : F.Nice X (Fr.pol b W) :=
  ((nice_const X _).add (((nice_const X _).mul (nice_pow (nice_e hy) 2)).add
    (Nice.sum _ fun ν _ => (nice_const X _).mul ((nice_e hy).mul (nice_d hy ν))))).add
    ((nice_const X _).mul (nice_pow (nice_e hy) 4))

lemma nice_J6 (hy : y ∈ X) (hb : F.Nice X b) (hW : F.Nice X W) : F.Nice X (Fr.J6 b W) :=
  hb.sub ((nice_pol hy).mul hW)

lemma pol_even (φ : 𝔽) : Fr.pol b W (-φ) = Fr.pol b W φ := by
  simp only [pol, map_neg, neg_mul_neg]
  have h1 : (-Fr.e φ) ^ 2 = Fr.e φ ^ 2 := by ring
  have h2 : (-Fr.e φ) ^ 4 = Fr.e φ ^ 4 := by ring
  rw [h1, h2]

lemma J6_even (hb : ∀ φ, b (-φ) = b φ) (hW : ∀ φ, W (-φ) = W φ) (φ : 𝔽) :
    Fr.J6 b W (-φ) = Fr.J6 b W φ := by
  rw [J6, J6, hb, hW, pol_even]

/-- 减去 `p W` 之后沿 `v` 的二、四阶导数。 -/
lemma Dr_J6 (hb : F.Nice X b) (hW : F.Nice X W) (v : 𝔽) :
    Dr 2 (Fr.J6 b W) v = Dr 2 b v - (c₀ b W * Dr 2 W v +
        2 * (Fr.c₂ b W * Fr.e v ^ 2 + ∑ ν, Fr.cx b W ν * (Fr.e v * Fr.d ν v)) * W 0) ∧
      Dr 4 (Fr.J6 b W) v = Dr 4 b v - (c₀ b W * Dr 4 W v +
        12 * (Fr.c₂ b W * Fr.e v ^ 2 + ∑ ν, Fr.cx b W ν * (Fr.e v * Fr.d ν v)) * Dr 2 W v +
          24 * (Fr.c₄ b W * Fr.e v ^ 4) * W 0) := by
  have hbs := hb.lineR v
  have hWs := hW.lineR v
  obtain ⟨p2, p4⟩ := iter_poly hWs (c₀ b W)
    (Fr.c₂ b W * Fr.e v ^ 2 + ∑ ν, Fr.cx b W ν * (Fr.e v * Fr.d ν v)) (Fr.c₄ b W * Fr.e v ^ 4)
  have e : (fun s : ℝ => Fr.J6 b W (s • v)) = fun s => b (s • v) - (c₀ b W +
      (Fr.c₂ b W * Fr.e v ^ 2 + ∑ ν, Fr.cx b W ν * (Fr.e v * Fr.d ν v)) * s ^ 2 +
        (Fr.c₄ b W * Fr.e v ^ 4) * s ^ 4) * W (s • v) := by
    funext s; rw [J6, pol_line]
  have hP : ContDiff ℝ nj fun s : ℝ => (c₀ b W +
      (Fr.c₂ b W * Fr.e v ^ 2 + ∑ ν, Fr.cx b W ν * (Fr.e v * Fr.d ν v)) * s ^ 2 +
        (Fr.c₄ b W * Fr.e v ^ 4) * s ^ 4) * W (s • v) :=
    ((contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).add
      (contDiff_const.mul (contDiff_id.pow 4))).mul hWs
  have sub : ∀ n : ℕ, n ≤ nj → iteratedDeriv n (fun s : ℝ => Fr.J6 b W (s • v)) 0 =
      iteratedDeriv n (fun s : ℝ => b (s • v)) 0 - iteratedDeriv n (fun s : ℝ => (c₀ b W +
      (Fr.c₂ b W * Fr.e v ^ 2 + ∑ ν, Fr.cx b W ν * (Fr.e v * Fr.d ν v)) * s ^ 2 +
        (Fr.c₄ b W * Fr.e v ^ 4) * s ^ 4) * W (s • v)) 0 := fun n hn => by
    rw [e]
    exact iteratedDeriv_fun_sub (hbs.of_le (by exact_mod_cast hn)).contDiffAt
      (hP.of_le (by exact_mod_cast hn)).contDiffAt
  constructor
  · rw [Dr, sub 2 (by norm_num [nj]), p2, zero_smul]; rfl
  · rw [Dr, sub 4 (by norm_num [nj]), p4, zero_smul]; rfl

/-- **规范条件。** -/
theorem J6_nrm (hy : y ∈ X) (hb : F.Nice X b) (hW : F.Nice X W) (h0 : W 0 ≠ 0) :
    Nrm0 (Fr.J6 b W) Fr.one Fr.ξ := by
  have hJ := nice_J6 (Fr := Fr) hy hb hW
  have q1 : Fr.c₂ b W * Fr.e Fr.one ^ 2 + ∑ ν, Fr.cx b W ν * (Fr.e Fr.one * Fr.d ν Fr.one) = Fr.c₂ b W := by
    simp [Fr.e_one, Fr.d_one]
  have k2 : 2 * Fr.c₂ b W * W 0 = Dr 2 b Fr.one - c₀ b W * Dr 2 W Fr.one := by
    rw [c₂]; field_simp
  have kx : ∀ ν, 2 * Fr.cx b W ν * W 0 = Br b Fr.one (Fr.ξ ν) - c₀ b W * Br W Fr.one (Fr.ξ ν) := fun ν => by
    rw [cx]; field_simp
  have k4 : 24 * Fr.c₄ b W * W 0 = Dr 4 b Fr.one - c₀ b W * Dr 4 W Fr.one - 12 * Fr.c₂ b W * Dr 2 W Fr.one := by
    rw [c₄]; field_simp
  have d2 : Dr 2 (Fr.J6 b W) Fr.one = 0 := by
    rw [(Dr_J6 hb hW _).1, q1]; linarith
  refine ⟨?_, ?_, fun ν => ?_, ?_⟩
  · have h1 := pol_line (Fr := Fr) (b := b) (W := W) 0 0
    rw [smul_zero] at h1
    rw [J6, h1, c₀]; field_simp; ring
  · rw [Dj_eq hJ (by norm_num [nj]), d2, Complex.ofReal_zero]
  · have q2 : Fr.c₂ b W * Fr.e (Fr.one + Fr.ξ ν) ^ 2 +
        ∑ ν', Fr.cx b W ν' * (Fr.e (Fr.one + Fr.ξ ν) * Fr.d ν' (Fr.one + Fr.ξ ν)) =
        Fr.c₂ b W + Fr.cx b W ν := by
      simp [Fr.e_one, Fr.e_ξ, Fr.d_one, Fr.d_ξ]
    have q3 : Fr.c₂ b W * Fr.e (Fr.ξ ν) ^ 2 +
        ∑ ν', Fr.cx b W ν' * (Fr.e (Fr.ξ ν) * Fr.d ν' (Fr.ξ ν)) = 0 := by
      simp [Fr.e_ξ]
    have h1 := kx ν
    have h2 : Br (Fr.J6 b W) Fr.one (Fr.ξ ν) = 0 := by
      rw [Br, d2, (Dr_J6 hb hW _).1, (Dr_J6 hb hW _).1, q2, q3]
      simp only [Br] at h1
      linarith
    rw [Bq_eq hJ, h2, Complex.ofReal_zero]
  · have h1 : Dr 4 (Fr.J6 b W) Fr.one = 0 := by
      rw [(Dr_J6 hb hW _).2, q1, Fr.e_one]; linarith
    rw [Dj_eq hJ (by norm_num [nj]), h1, Complex.ofReal_zero]

/-- 系数是 `b` 的线性泛函。 -/
theorem coef_lin {b' : 𝔽 → ℝ} (hb : F.Nice X b) (hb' : F.Nice X b') (t : ℝ) :
    c₀ (fun φ => t * b φ + b' φ) W = t * c₀ b W + c₀ b' W ∧
      Fr.c₂ (fun φ => t * b φ + b' φ) W = t * Fr.c₂ b W + Fr.c₂ b' W ∧
      (∀ ν, Fr.cx (fun φ => t * b φ + b' φ) W ν = t * Fr.cx b W ν + Fr.cx b' W ν) ∧
      Fr.c₄ (fun φ => t * b φ + b' φ) W = t * Fr.c₄ b W + Fr.c₄ b' W := by
  have hD : ∀ {j : ℕ}, j ≤ nj → ∀ v, Dr j (fun φ => t * b φ + b' φ) v = t * Dr j b v + Dr j b' v := by
    intro j hj v
    have h1 := ((hb.lineR v).of_le (by exact_mod_cast hj : ((j : ℕ) : WithTop ℕ∞) ≤ nj)).contDiffAt (x := 0)
    have h2 := ((hb'.lineR v).of_le (by exact_mod_cast hj : ((j : ℕ) : WithTop ℕ∞) ≤ nj)).contDiffAt (x := 0)
    simp only [Dr]
    rw [iteratedDeriv_fun_add (contDiffAt_const.mul h1) h2, iteratedDeriv_const_mul_field]
  have n2 : 2 ≤ nj := by norm_num [nj]
  have n4 : 4 ≤ nj := by norm_num [nj]
  have e0 : c₀ (fun φ => t * b φ + b' φ) W = t * c₀ b W + c₀ b' W := by simp only [c₀]; ring
  have e2 : Fr.c₂ (fun φ => t * b φ + b' φ) W = t * Fr.c₂ b W + Fr.c₂ b' W := by
    simp only [c₂, e0, hD n2]; ring
  refine ⟨e0, e2, fun ν => ?_, ?_⟩
  · simp only [cx, e0, Br, hD n2]; ring
  · simp only [c₄, e0, e2, hD n4]; ring

/-! ### 界 -/

/-- 系数的界。 -/
theorem coef_bd (hb : F.Nice X b) (hW : F.Nice X W) {B : ℝ} (hB : 0 ≤ B)
    (hbB : ∀ f, (∀ x ∈ X, F.p x f ≤ 1) → J (fun s : ℝ => ((b (s • f) : ℝ) : ℂ)) 0 ≤ B)
    (hWB : ∀ f, (∀ x ∈ X, F.p x f ≤ 1) → J (fun s : ℝ => ((W (s • f) : ℝ) : ℂ)) 0 ≤ 2 ^ 8)
    (h0 : 0 < W 0) (hWi : (W 0)⁻¹ ≤ 2 ^ 8) (h1 : ∀ x ∈ X, F.p x Fr.one ≤ 1)
    (hξ : ∀ x ∈ X, ∀ ν, F.p x (Fr.ξ ν) ≤ 15) :
    |c₀ b W| ≤ 2 ^ 8 * B ∧ |Fr.c₂ b W| ≤ 2 ^ 25 * B ∧ (∀ ν, |Fr.cx b W ν| ≤ 2 ^ 33 * B) ∧
      |Fr.c₄ b W| ≤ 2 ^ 42 * B := by
  have n2 : 2 ≤ nj := by norm_num [nj]
  have n4 : 4 ≤ nj := by norm_num [nj]
  have hWi0 : 0 ≤ (W 0)⁻¹ := (inv_pos.2 h0).le
  have b0 : |c₀ b W| ≤ 2 ^ 8 * B := by
    have h2 := (norm_le_J _ _).trans (hbB 0 fun x _ => by rw [map_zero]; exact zero_le_one)
    simp only [smul_zero, Complex.norm_real, Real.norm_eq_abs] at h2
    rw [c₀, div_eq_mul_inv, abs_mul, abs_of_nonneg hWi0]
    calc _ ≤ B * 2 ^ 8 := mul_le_mul h2 hWi hWi0 hB
      _ = _ := by ring
  have b1 := Dr_le hb hbB n2 one_pos h1
  have w1 := Dr_le hW hWB n2 one_pos h1
  have b4 := Dr_le hb hbB n4 one_pos h1
  have w4 := Dr_le hW hWB n4 one_pos h1
  norm_num [Nat.factorial] at b1 w1 b4 w4
  have bx : ∀ ν, |Br b Fr.one (Fr.ξ ν)| ≤ 964 * B ∧ |Br W Fr.one (Fr.ξ ν)| ≤ 964 * 2 ^ 8 := fun ν => by
    have hs : ∀ x ∈ X, F.p x (Fr.one + Fr.ξ ν) ≤ 16 := fun x hx =>
      (map_add_le_add _ _ _).trans (by linarith [h1 x hx, hξ x hx ν])
    have b2 := Dr_le hb hbB n2 (by norm_num : (0 : ℝ) < 16) hs
    have w2 := Dr_le hW hWB n2 (by norm_num : (0 : ℝ) < 16) hs
    have b3 := Dr_le hb hbB n2 (by norm_num : (0 : ℝ) < 15) fun x hx => hξ x hx ν
    have w3 := Dr_le hW hWB n2 (by norm_num : (0 : ℝ) < 15) fun x hx => hξ x hx ν
    norm_num [Nat.factorial] at b2 w2 b3 w3
    have tr : ∀ p q r : ℝ, |p - q - r| ≤ |p| + |q| + |r| := fun p q r =>
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    constructor
    · refine (tr _ _ _).trans ?_; linarith
    · refine (tr _ _ _).trans ?_; linarith
  have c2b : |Fr.c₂ b W| ≤ 2 ^ 25 * B := by
    rw [c₂, div_eq_mul_inv, abs_mul, mul_inv, abs_mul, abs_of_nonneg hWi0]
    have h3 : |Dr 2 b Fr.one - c₀ b W * Dr 2 W Fr.one| ≤ 2 * B + 2 ^ 8 * B * 512 := by
      refine (abs_sub _ _).trans (add_le_add (by linarith) ?_)
      rw [abs_mul]; exact mul_le_mul b0 (by linarith) (abs_nonneg _) (by positivity)
    calc _ ≤ (2 * B + 2 ^ 8 * B * 512) * (|(2 : ℝ)⁻¹| * 2 ^ 8) := by gcongr
      _ ≤ _ := by norm_num; nlinarith
  refine ⟨b0, c2b, fun ν => ?_, ?_⟩
  · obtain ⟨h3, h4⟩ := bx ν
    rw [cx, div_eq_mul_inv, abs_mul, mul_inv, abs_mul, abs_of_nonneg hWi0]
    have h5 : |Br b Fr.one (Fr.ξ ν) - c₀ b W * Br W Fr.one (Fr.ξ ν)| ≤
        964 * B + 2 ^ 8 * B * (964 * 2 ^ 8) := by
      refine (abs_sub _ _).trans (add_le_add h3 ?_)
      rw [abs_mul]; exact mul_le_mul b0 h4 (abs_nonneg _) (by positivity)
    calc _ ≤ (964 * B + 2 ^ 8 * B * (964 * 2 ^ 8)) * (|(2 : ℝ)⁻¹| * 2 ^ 8) := by gcongr
      _ ≤ _ := by norm_num; nlinarith
  · rw [c₄, div_eq_mul_inv, abs_mul, mul_inv, abs_mul, abs_of_nonneg hWi0]
    have h5 : |Dr 4 b Fr.one - c₀ b W * Dr 4 W Fr.one - 12 * Fr.c₂ b W * Dr 2 W Fr.one| ≤
        24 * B + 2 ^ 8 * B * 6144 + 12 * (2 ^ 25 * B) * 512 := by
      refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (by linarith) ?_)) ?_)
      · rw [abs_mul]; exact mul_le_mul b0 (by linarith) (abs_nonneg _) (by positivity)
      · rw [abs_mul, abs_mul]
        have : |(12 : ℝ)| = 12 := by norm_num
        rw [this]
        exact mul_le_mul (mul_le_mul_of_nonneg_left c2b (by norm_num)) (by linarith) (abs_nonneg _) (by positivity)
    calc _ ≤ (24 * B + 2 ^ 8 * B * 6144 + 12 * (2 ^ 25 * B) * 512) * (|(24 : ℝ)⁻¹| * 2 ^ 8) := by gcongr
      _ ≤ _ := by norm_num; nlinarith

/-- 线性泛函沿直线的射流。 -/
lemma J_lin {ℓ : 𝔽 →ₗ[ℝ] ℝ} (hl : ∀ φ, |ℓ φ| ≤ F.p y φ) {φ f : 𝔽} (hf : F.p y f ≤ 1) :
    J (fun s : ℝ => ((ℓ (φ + s • f) : ℝ) : ℂ)) 0 ≤ 4 * (1 + F.p y φ) := by
  have h0 : 0 ≤ F.p y φ := apply_nonneg _ _
  have h1 := Jn_entire (H := fun z : ℂ => (ℓ φ : ℂ) + z * (ℓ f : ℂ)) (by fun_prop) (M := F.p y φ + 2)
    (by linarith) (fun z hz => by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [Complex.norm_real, Real.norm_eq_abs]; exact hl φ
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc _ ≤ 2 * 1 := mul_le_mul hz ((hl f).trans hf) (abs_nonneg _) (by norm_num)
          _ = 2 := by norm_num) nj
  have h2 : (fun s : ℝ => ((ℓ (φ + s • f) : ℝ) : ℂ)) = fun s : ℝ => (ℓ φ : ℂ) + (s : ℂ) * (ℓ f : ℂ) := by
    funext s; rw [map_add, map_smul, smul_eq_mul]; push_cast; ring
  rw [h2]
  exact h1.trans (by linarith)

/-- **`b - p W` 的界。** -/
theorem J6_bd (hy : y ∈ X) (hb : F.Nice X b) (hW : F.Nice X W) {B : ℝ} (hB : 0 ≤ B) {q : 𝔽 → ℝ}
    (hq : ∀ φ, 1 ≤ q φ) (hq0 : q 0 = 1)
    (hbB : ∀ φ f, (∀ x ∈ X, F.p x f ≤ 1) → J (fun s : ℝ => ((b (φ + s • f) : ℝ) : ℂ)) 0 ≤ B * q φ)
    (hWB : ∀ φ f, (∀ x ∈ X, F.p x f ≤ 1) → J (fun s : ℝ => ((W (φ + s • f) : ℝ) : ℂ)) 0 ≤ 2 ^ 8)
    (h0 : 0 < W 0) (hWi : (W 0)⁻¹ ≤ 2 ^ 8) (h1 : ∀ x ∈ X, F.p x Fr.one ≤ 1)
    (hξ : ∀ x ∈ X, ∀ ν, F.p x (Fr.ξ ν) ≤ 15) {φ f : 𝔽} (hf : ∀ x ∈ X, F.p x f ≤ 1) :
    J (fun s : ℝ => ((Fr.J6 b W (φ + s • f) : ℝ) : ℂ)) 0 ≤ 2 ^ 60 * B * ((1 + F.p y φ) ^ 4 * q φ) := by
  obtain ⟨k0, k2, kx, k4⟩ := coef_bd (Fr := Fr) hb hW hB
    (fun f hf => by simpa only [zero_add, hq0, mul_one] using hbB 0 f hf)
    (fun f hf => by simpa only [zero_add] using hWB 0 f hf) h0 hWi h1 hξ
  set N := 1 + F.p y φ with hN
  have hN1 : 1 ≤ N := by have : 0 ≤ F.p y φ := apply_nonneg _ _; linarith
  have hN0 : 0 ≤ N := zero_le_one.trans hN1
  have he := J_lin Fr.e_le (φ := φ) (hf y hy)
  have hd : ∀ ν, J (fun s : ℝ => ((Fr.d ν (φ + s • f) : ℝ) : ℂ)) 0 ≤ 4 * N := fun ν =>
    J_lin (Fr.d_le ν) (φ := φ) (hf y hy)
  rw [← hN] at he
  have ne := nice_e (Fr := Fr) hy
  have nd := nice_d (Fr := Fr) hy
  have sq : ∀ {a a' : 𝔽 → ℝ}, F.Nice X a → F.Nice X a' → ∀ {A A' : ℝ}, 0 ≤ A →
      J (fun s : ℝ => ((a (φ + s • f) : ℝ) : ℂ)) 0 ≤ A → J (fun s : ℝ => ((a' (φ + s • f) : ℝ) : ℂ)) 0 ≤ A' →
      J (fun s : ℝ => ((a (φ + s • f) * a' (φ + s • f) : ℝ) : ℂ)) 0 ≤ A * A' := by
    intro a a' ha ha' A A' hA h2 h3
    simp only [Complex.ofReal_mul]
    exact (J_mul_le (ha.d2 φ f 0) (ha'.d2 φ f 0)).trans (mul_le_mul h2 h3 (J_nonneg _ _) hA)
  have ad : ∀ {a a' : 𝔽 → ℝ}, F.Nice X a → F.Nice X a' → ∀ {A A' : ℝ},
      J (fun s : ℝ => ((a (φ + s • f) : ℝ) : ℂ)) 0 ≤ A → J (fun s : ℝ => ((a' (φ + s • f) : ℝ) : ℂ)) 0 ≤ A' →
      J (fun s : ℝ => ((a (φ + s • f) + a' (φ + s • f) : ℝ) : ℂ)) 0 ≤ A + A' := by
    intro a a' ha ha' A A' h2 h3
    simp only [Complex.ofReal_add]
    exact (J_add_le (ha.d2 φ f 0) (ha'.d2 φ f 0)).trans (add_le_add h2 h3)
  have cm : ∀ {a : 𝔽 → ℝ}, F.Nice X a → ∀ {c C A : ℝ}, |c| ≤ C → 
      J (fun s : ℝ => ((a (φ + s • f) : ℝ) : ℂ)) 0 ≤ A → J (fun s : ℝ => ((c * a (φ + s • f) : ℝ) : ℂ)) 0 ≤ C * A := by
    intro a ha c C A hc h2
    simp only [Complex.ofReal_mul]
    refine (J_smul_le _ (ha.d2 φ f 0)).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hc h2 (J_nonneg _ _) ((abs_nonneg _).trans hc)
  have h4N : 0 ≤ 4 * N := by linarith
  have e2 : J (fun s : ℝ => ((Fr.e (φ + s • f) ^ 2 : ℝ) : ℂ)) 0 ≤ (4 * N) ^ 2 := by
    simpa only [← pow_two] using sq ne ne h4N he he
  have e4 : J (fun s : ℝ => ((Fr.e (φ + s • f) ^ 4 : ℝ) : ℂ)) 0 ≤ (4 * N) ^ 4 := by
    have h2 := sq (nice_pow ne 2) (nice_pow ne 2) (by positivity) e2 e2
    simpa only [← pow_add] using h2
  have ex : ∀ ν, J (fun s : ℝ => ((Fr.e (φ + s • f) * Fr.d ν (φ + s • f) : ℝ) : ℂ)) 0 ≤ (4 * N) ^ 2 := fun ν => by
    simpa only [← pow_two] using sq ne (nd ν) h4N he (hd ν)
  have ns : ∀ ν, F.Nice X fun φ => Fr.cx b W ν * (Fr.e φ * Fr.d ν φ) := fun ν =>
    (nice_const X _).mul (ne.mul (nd ν))
  have esum : J (fun s : ℝ => ((∑ ν, Fr.cx b W ν * (Fr.e (φ + s • f) * Fr.d ν (φ + s • f)) : ℝ) : ℂ)) 0 ≤
      3 * (2 ^ 33 * B * (4 * N) ^ 2) := by
    simp only [Complex.ofReal_sum]
    refine (J_sum_le univ fun ν _ => (ns ν).d2 φ f 0).trans ?_
    refine (sum_le_sum fun ν _ => cm (ne.mul (nd ν)) (kx ν) (ex ν)).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have hpol : J (fun s : ℝ => ((Fr.pol b W (φ + s • f) : ℝ) : ℂ)) 0 ≤ 2 ^ 51 * B * N ^ 4 := by
    have h2 := ad ((nice_const X (c₀ b W)).add (((nice_const X _).mul (nice_pow ne 2)).add
      (Nice.sum univ fun ν _ => ns ν))) ((nice_const X (Fr.c₄ b W)).mul (nice_pow ne 4))
      (ad (nice_const X (c₀ b W)) (((nice_const X _).mul (nice_pow ne 2)).add
        (Nice.sum univ fun ν _ => ns ν)) (A := 2 ^ 8 * B)
        (by rw [J_const, Complex.norm_real, Real.norm_eq_abs]; exact k0)
        (ad ((nice_const X _).mul (nice_pow ne 2)) (Nice.sum univ fun ν _ => ns ν)
          (cm (nice_pow ne 2) k2 e2) esum)) (cm (nice_pow ne 4) k4 e4)
    refine h2.trans ?_
    have m2 : N ^ 2 ≤ N ^ 4 := pow_le_pow_right₀ hN1 (by norm_num)
    have m0 : 1 ≤ N ^ 4 := one_le_pow₀ hN1
    have t0 : 2 ^ 8 * B ≤ 2 ^ 8 * (B * N ^ 4) := by
      have := mul_le_mul_of_nonneg_left m0 hB; linarith
    have t2 : B * N ^ 2 ≤ B * N ^ 4 := mul_le_mul_of_nonneg_left m2 hB
    have hBN : 0 ≤ B * N ^ 4 := by positivity
    calc _ = 2 ^ 8 * B + (2 ^ 25 * 16 + 3 * 2 ^ 33 * 16) * (B * N ^ 2) + 2 ^ 42 * 256 * (B * N ^ 4) := by ring
      _ ≤ 2 ^ 8 * (B * N ^ 4) + (2 ^ 25 * 16 + 3 * 2 ^ 33 * 16) * (B * N ^ 4) + 2 ^ 42 * 256 * (B * N ^ 4) := by
          gcongr
      _ ≤ _ := by nlinarith
  have hN4 : 0 ≤ N ^ 4 := pow_nonneg hN0 4
  have hp0 : 0 ≤ 2 ^ 51 * B * N ^ 4 := mul_nonneg (mul_nonneg (pow_nonneg zero_le_two 51) hB) hN4
  have hPW := sq (nice_pol (Fr := Fr) (b := b) (W := W) hy) hW hp0 hpol (hWB φ f hf)
  have hfin : J (fun s : ℝ => ((Fr.J6 b W (φ + s • f) : ℝ) : ℂ)) 0 ≤ B * q φ + 2 ^ 51 * B * N ^ 4 * 2 ^ 8 := by
    simp only [J6, Complex.ofReal_sub]
    exact (J_sub_le (hb.d2 φ f 0) (((nice_pol hy).mul hW).d2 φ f 0)).trans (add_le_add (hbB φ f hf) hPW)
  refine hfin.trans ?_
  have m0 : 1 ≤ N ^ 4 := one_le_pow₀ hN1
  have u1 : B * q φ ≤ B * (N ^ 4 * q φ) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (zero_le_one.trans (hq φ)) m0) hB
  have u2 : B * N ^ 4 ≤ B * (N ^ 4 * q φ) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) (hq φ)) hB
  have u0 : 0 ≤ B * (N ^ 4 * q φ) := by have := hq φ; positivity
  calc _ = B * q φ + 2 ^ 59 * (B * N ^ 4) := by ring
    _ ≤ B * (N ^ 4 * q φ) + 2 ^ 59 * (B * (N ^ 4 * q φ)) := by gcongr
    _ ≤ _ := by nlinarith

end Frame

end Flow

end ConformalPhi4
