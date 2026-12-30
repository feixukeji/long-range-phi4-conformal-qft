/-
二阶活动度 `Q(X, φ; C, w, g)`（附录 B 的 B0），写成 `Shape` 的形式。

`w^{(2)}`、`w^{(3)}` 的核本身不可积；`:(φ_x² - φ_y²)²:_C` 与 `:(φ_x - φ_y)²:_C` 都带一个因子 `|x - y|²`
（场是 Lipschitz 的，`C(0) - C(x) = O(|x|²)`），除以它、乘进核里之后，核受 `nk` 控制。
-/
import ConformalPhi4.Kernel
import ConformalPhi4.ExpDiff
import ConformalPhi4.Num156

open Finset MeasureTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling JetN PolFun ConformalPhi4.Lattice Cluster

/-- Wick 协方差与核。 -/
structure CW where
  C : E3 → ℝ
  w1 : E3 → ℝ
  w2 : E3 → ℝ
  w3 : E3 → ℝ

namespace CW

/-- 前提 `(C1)`–`(C5)`、`w ∈ 𝒲` 中用到的部分。 -/
structure Ok (c : CW) (B : ℝ) : Prop where
  Cm : Measurable c.C
  m1 : Measurable c.w1
  m2 : Measurable c.w2
  m3 : Measurable c.w3
  C_le : ∀ x, |c.C x| ≤ B
  C_sub : ∀ x, |c.C 0 - c.C x| ≤ B * ‖x‖ ^ 2
  s1 : ∀ x, 1 ≤ ‖x‖ → c.w1 x = 0
  s2 : ∀ x, 1 ≤ ‖x‖ → c.w2 x = 0
  s3 : ∀ x, 1 ≤ ‖x‖ → c.w3 x = 0
  l1 : ∀ x ≠ 0, |c.w1 x| ≤ B * ‖x‖ ^ (-(7 / 4) : ℝ)
  l2 : ∀ x ≠ 0, |c.w2 x| ≤ B * ‖x‖ ^ (-(13 / 4) : ℝ)
  l3 : ∀ x ≠ 0, |c.w3 x| ≤ B * ‖x‖ ^ (-(19 / 4) : ℝ)

/-- 两组数据相差 `O(δ)`。 -/
structure Nr (c c' : CW) (δ : ℝ) : Prop where
  C_le : ∀ x, |c.C x - c'.C x| ≤ δ
  C_sub : ∀ x, |(c.C 0 - c.C x) - (c'.C 0 - c'.C x)| ≤ δ * ‖x‖ ^ 2
  l1 : ∀ x ≠ 0, |c.w1 x - c'.w1 x| ≤ δ * ‖x‖ ^ (-(7 / 4) : ℝ)
  l2 : ∀ x ≠ 0, |c.w2 x - c'.w2 x| ≤ δ * ‖x‖ ^ (-(13 / 4) : ℝ)
  l3 : ∀ x ≠ 0, |c.w3 x - c'.w3 x| ≤ δ * ‖x‖ ^ (-(19 / 4) : ℝ)

end CW

/-- `:φ_x³ φ_y³:_C`，`c₀ = C(0)`，`r = C(x - y)`。 -/
def W33 (u v c₀ r : ℝ) : ℝ :=
  u ^ 3 * v ^ 3 - 3 * c₀ * (u * v ^ 3 + u ^ 3 * v) + 9 * c₀ ^ 2 * u * v - 9 * r * u ^ 2 * v ^ 2 +
    9 * c₀ * r * (u ^ 2 + v ^ 2) - 9 * c₀ ^ 2 * r + 18 * r ^ 2 * u * v - 6 * r ^ 3

/-- `:(φ_x² - φ_y²)²:_C`。 -/
def W22 (u v c₀ r : ℝ) : ℝ :=
  (u ^ 2 - v ^ 2) ^ 2 - 4 * c₀ * (u - v) ^ 2 - 8 * (c₀ - r) * u * v + 4 * (c₀ - r) * (c₀ + r)

/-- `:(φ_x - φ_y)²:_C`。 -/
def W11 (u v c₀ r : ℝ) : ℝ := (u - v) ^ 2 - 2 * c₀ + 2 * r

/-- 多项式（变量：`g, ŵ₁, ŵ₂, ŵ₃, C(0), C(x-y), (C(0) - C(x-y))/|x-y|², φ_x, φ_y, (φ_x - φ_y)/|x-y|`）。 -/
noncomputable def ΦQ (v : Fin 10 → ℂ) : ℂ :=
  v 0 ^ 2 * (((8 : ℝ) : ℂ) * v 1 * (v 7 ^ 3 * v 8 ^ 3 - ((3 : ℝ) : ℂ) * v 4 * (v 7 * v 8 ^ 3 + v 7 ^ 3 * v 8) +
      ((9 : ℝ) : ℂ) * v 4 ^ 2 * v 7 * v 8 - ((9 : ℝ) : ℂ) * v 5 * v 7 ^ 2 * v 8 ^ 2 +
      ((9 : ℝ) : ℂ) * v 4 * v 5 * (v 7 ^ 2 + v 8 ^ 2) - ((9 : ℝ) : ℂ) * v 4 ^ 2 * v 5 +
      ((18 : ℝ) : ℂ) * v 5 ^ 2 * v 7 * v 8 - ((6 : ℝ) : ℂ) * v 5 ^ 3) -
    ((18 : ℝ) : ℂ) * v 2 * (v 9 ^ 2 * (v 7 + v 8) ^ 2 - ((4 : ℝ) : ℂ) * v 4 * v 9 ^ 2 -
      ((8 : ℝ) : ℂ) * v 6 * v 7 * v 8 + ((4 : ℝ) : ℂ) * v 6 * (v 4 + v 5)) -
    ((24 : ℝ) : ℂ) * v 3 * (v 9 ^ 2 - ((2 : ℝ) : ℂ) * v 6))

lemma ΦQ_pol : IsPol ΦQ := by
  have P : ∀ i, IsPol (ι := Fin 10) fun v => v i := fun i => IsPol.proj i
  have K : ∀ c : ℝ, IsPol (ι := Fin 10) fun _ => (c : ℂ) := fun c => IsPol.const c
  unfold ΦQ
  repeat' first | exact P _ | exact K _ | refine IsPol.sub ?_ ?_ | refine IsPol.add ?_ ?_ | refine IsPol.pow ?_ _ |
    refine IsPol.mul ?_ ?_

/-- 除以核之后的 `w`。 -/
noncomputable def wh (w : E3 → ℝ) (m : ℕ) (x : E3) : ℝ := w x * ‖x‖ ^ m / nk x

lemma wh_meas {w : E3 → ℝ} (hw : Measurable w) (m : ℕ) : Measurable (wh w m) :=
  (hw.mul (measurable_norm.pow_const m)).div nk_meas

lemma nk_pos {x : E3} (h0 : ∀ k, x k ≠ 0) (h1 : ‖x‖ < 1) : 0 < nk x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 fun h => h0 0 (by rw [h]; rfl)
  have := le_nk h0 h1 (s := 0) (by norm_num)
  rw [neg_zero, Real.rpow_zero] at this; linarith

lemma wh_le {w : E3 → ℝ} {m : ℕ} {s B : ℝ} (hB : 0 ≤ B) (hs : s - m ≤ 11 / 4) {x : E3} (h0 : ∀ k, x k ≠ 0)
    (h1 : 1 ≤ ‖x‖ → w x = 0) (h : |w x| ≤ B * ‖x‖ ^ (-s)) : |wh w m x| ≤ B := by
  by_cases hx : 1 ≤ ‖x‖
  · rw [wh, h1 hx]; simpa using hB
  · push Not at hx
    have hpos : 0 < ‖x‖ := norm_pos_iff.2 fun h => h0 0 (by rw [h]; rfl)
    have hn := nk_pos h0 hx
    rw [wh, abs_div, abs_mul, abs_of_pos hn, abs_of_nonneg (by positivity : 0 ≤ ‖x‖ ^ m), div_le_iff₀ hn]
    calc |w x| * ‖x‖ ^ m ≤ B * ‖x‖ ^ (-s) * ‖x‖ ^ m := mul_le_mul_of_nonneg_right h (by positivity)
      _ = B * ‖x‖ ^ (-(s - m)) := by
          rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hpos]; congr 2; ring
      _ ≤ B * nk x := mul_le_mul_of_nonneg_left (le_nk h0 hx hs) hB

lemma wh_eq {w : E3 → ℝ} {m : ℕ} {x : E3} (h0 : ∀ k, x k ≠ 0) (h1 : 1 ≤ ‖x‖ → w x = 0) :
    nk x * wh w m x = w x * ‖x‖ ^ m := by
  by_cases hx : 1 ≤ ‖x‖
  · rw [wh, h1 hx]; simp
  · push Not at hx
    rw [wh, mul_div_cancel₀ _ (nk_pos h0 hx).ne']

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] {L : ℕ} {F : Fld 𝔽 L}

namespace FSp

variable (E : FSp F)

/-- 点对处的场值与差商。 -/
noncomputable def eQ (j : ℕ) (r : E3 × E3) : Fin 10 → 𝔽 →ₗ[ℝ] ℝ :=
  ![0, 0, 0, 0, 0, 0, 0, E.evj j r.1, E.evj j r.2, ‖r.1 - r.2‖⁻¹ • (E.evj j r.1 - E.evj j r.2)]

/-- 系数。 -/
noncomputable def θQ (c : CW) (g : ℝ) (r : E3 × E3) : Fin 10 → ℝ :=
  ![g, wh c.w1 0 (r.1 - r.2), wh c.w2 2 (r.1 - r.2), wh c.w3 2 (r.1 - r.2), c.C 0, c.C (r.1 - r.2),
    (c.C 0 - c.C (r.1 - r.2)) / ‖r.1 - r.2‖ ^ 2, 0, 0, 0]

/-- `Q(X, φ; C, w, g)`。 -/
noncomputable def Qf (j : ℕ) (X : Finset Blk) (c : CW) (g : ℝ) (φ : 𝔽) : ℝ :=
  g ^ 2 * ∫ r in tX X,
    (8 * c.w1 (r.1 - r.2) * W33 (E.evj j r.1 φ) (E.evj j r.2 φ) (c.C 0) (c.C (r.1 - r.2)) -
      18 * c.w2 (r.1 - r.2) * W22 (E.evj j r.1 φ) (E.evj j r.2 φ) (c.C 0) (c.C (r.1 - r.2)) -
      24 * c.w3 (r.1 - r.2) * W11 (E.evj j r.1 φ) (E.evj j r.2 φ) (c.C 0) (c.C (r.1 - r.2)))

/-- 恰由两个块（可以相同）组成的连通集，两块接触。 -/
lemma tch_pair (hL : 0 < L) {X : Finset Blk} (hX : Conn (Tch L) X) {a b : Blk} (ha : a ∈ X) (hb : b ∈ X)
    (h : ∀ x ∈ X, x = a ∨ x = b) : Tch L a b := by
  by_contra hn
  have h1 : Closed (Tch L) X {a} := by
    intro x hx y hy hyA hxy
    rw [mem_singleton] at hx hyA
    rcases h y hy with h2 | h2
    · exact hyA h2
    · rw [hx, h2] at hxy; exact hn hxy
  have h2 := hX.2 {a} (singleton_subset_iff.2 ha) (singleton_nonempty a) h1
  have h3 : b = a := mem_singleton.1 (by rw [h2]; exact hb)
  rw [h3] at hn; exact hn (tch_refl hL a)

lemma eQ_le (hL : 0 < L) {j : ℕ} {X : Finset Blk} (hX : IsPoly L j X) :
    ∀ᵐ r ∂((volume : Measure (E3 × E3)).restrict (tX X)), ∀ i φ, |E.eQ j r i φ| ≤ 12 * E.h * ∑ x ∈ X, F.p x φ := by
  refine (ae_restrict_iff' (tX_meas X)).2 (Eventually.of_forall fun r hr => ?_)
  obtain ⟨a, ha, b, hb, h1, h2, h3⟩ := hr
  have hh := E.h_pos
  have hP : ∀ (φ : 𝔽), ∀ x ∈ X, F.p x φ ≤ ∑ x ∈ X, F.p x φ := fun φ x hx =>
    single_le_sum (f := fun x => F.p x φ) (fun x _ => apply_nonneg _ _) hx
  have h0 : ∀ φ : 𝔽, 0 ≤ ∑ x ∈ X, F.p x φ := fun φ => sum_nonneg fun x _ => apply_nonneg _ _
  have hz : ∀ φ : 𝔽, |(0 : 𝔽 →ₗ[ℝ] ℝ) φ| ≤ 12 * E.h * ∑ x ∈ X, F.p x φ := fun φ => by
    have := h0 φ
    simp only [LinearMap.zero_apply, abs_zero]; positivity
  have hev : ∀ x ∈ X, ∀ y ∈ cb x, ∀ φ : 𝔽, |E.evj j y φ| ≤ 12 * E.h * ∑ x ∈ X, F.p x φ := by
    intro x hx y hy φ
    have h4 := E.evj_le hy φ
    rw [hX.2 x hx] at h4
    refine h4.trans ?_
    have := mul_le_mul_of_nonneg_left (hP φ x hx) hh.le
    have h5 := mul_nonneg hh.le (h0 φ)
    linarith
  intro i φ
  fin_cases i
  · exact hz φ
  · exact hz φ
  · exact hz φ
  · exact hz φ
  · exact hz φ
  · exact hz φ
  · exact hz φ
  · exact hev a ha _ h1 φ
  · exact hev b hb _ h2 φ
  · show |‖r.1 - r.2‖⁻¹ * (E.evj j r.1 φ - E.evj j r.2 φ)| ≤ _
    have h4 := E.lip a b r.1 r.2 (by rw [hX.2 a ha, hX.2 b hb]) (tch_pair hL hX.1 ha hb h3) h1 h2 φ
    rw [hX.2 a ha] at h4
    have h5 : E.evj j r.1 φ - E.evj j r.2 φ =
        (L : ℝ) ^ ((j : ℝ) * E.dφ) * (E.ev ((L : ℝ) ^ j • r.1) φ - E.ev ((L : ℝ) ^ j • r.2) φ) := by
      simp only [evj, LinearMap.smul_apply, smul_eq_mul]; ring
    rw [h5, abs_mul, abs_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
    have h6 : F.p a φ + F.p b φ ≤ 2 * ∑ x ∈ X, F.p x φ := by
      have := hP φ a ha; have := hP φ b hb; linarith
    have h7 : 0 ≤ F.p a φ + F.p b φ := add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
    have h8 : ‖r.1 - r.2‖⁻¹ * ‖r.1 - r.2‖ ≤ 1 := inv_mul_le_one
    calc _ ≤ ‖r.1 - r.2‖⁻¹ * (6 * E.h * ‖r.1 - r.2‖ * (F.p a φ + F.p b φ)) :=
          mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 (norm_nonneg _))
      _ = 6 * E.h * (F.p a φ + F.p b φ) * (‖r.1 - r.2‖⁻¹ * ‖r.1 - r.2‖) := by ring
      _ ≤ 6 * E.h * (F.p a φ + F.p b φ) * 1 := mul_le_mul_of_nonneg_left h8 (by positivity)
      _ ≤ _ := by nlinarith

/-- `Q` 的形状。 -/
noncomputable def SQ (hL : 0 < L) (j : ℕ) (X : Finset Blk) (hX : IsPoly L j X) : Shape F X where
  α := E3 × E3
  m := volume.restrict (tX X)
  κ := fun r => nk (r.1 - r.2)
  κm := nk_meas.comp (measurable_fst.sub measurable_snd)
  κi := kern_int X
  κ0 := fun r => nk_nonneg _
  ι := Fin 10
  Φ := ΦQ
  pol := ΦQ_pol
  e := E.eQ j
  em := by
    have h1 : Measurable fun q : 𝔽 × (E3 × E3) => E.evj j q.2.1 q.1 :=
      (E.evj_meas j).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have h2 : Measurable fun q : 𝔽 × (E3 × E3) => E.evj j q.2.2 q.1 :=
      (E.evj_meas j).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    have h3 : Measurable fun q : 𝔽 × (E3 × E3) => ‖q.2.1 - q.2.2‖⁻¹ :=
      (measurable_norm.comp ((measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd))).inv
    intro i
    fin_cases i
    · exact measurable_const
    · exact measurable_const
    · exact measurable_const
    · exact measurable_const
    · exact measurable_const
    · exact measurable_const
    · exact measurable_const
    · exact h1
    · exact h2
    · exact h3.mul (h1.sub h2)
  cE := 12 * E.h
  cE0 := by have := E.h_pos; positivity
  e_le := E.eQ_le hL hX

variable {E}

lemma ae_ne' (X : Finset Blk) : ∀ᵐ r ∂((volume : Measure (E3 × E3)).restrict (tX X)), ∀ k, (r.1 - r.2) k ≠ 0 :=
  ae_restrict_of_ae ae_ne

/-- `Q` 等于它的形状的积分。 -/
theorem Qf_eq (hL : 0 < L) {j : ℕ} {X : Finset Blk} (hX : IsPoly L j X) {c : CW} {B : ℝ} (hc : c.Ok B) (g : ℝ) :
    E.Qf j X c g = (E.SQ hL j X hX).T (θQ c g) := by
  funext φ
  show _ = ∫ r in tX X, nk (r.1 - r.2) * (ΦQ fun i => ((θQ c g r i + E.eQ j r i φ : ℝ) : ℂ)).re
  rw [Qf, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne' X] with r hr
  set x := r.1 - r.2 with hx
  set u := E.evj j r.1 φ with hu
  set v := E.evj j r.2 φ with hv
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 fun h => hr 0 (by rw [h]; rfl)
  set d := ‖x‖⁻¹ * (u - v) with hd
  have e1 := wh_eq (w := c.w1) (m := 0) hr (hc.s1 x)
  have e2 := wh_eq (w := c.w2) (m := 2) hr (hc.s2 x)
  have e3 := wh_eq (w := c.w3) (m := 2) hr (hc.s3 x)
  rw [pow_zero, mul_one] at e1
  set G := (c.C 0 - c.C x) / ‖x‖ ^ 2 with hG
  have h1 : (ΦQ fun i => ((θQ c g r i + E.eQ j r i φ : ℝ) : ℂ)) =
      ((g ^ 2 * (8 * wh c.w1 0 x * W33 u v (c.C 0) (c.C x) -
        18 * wh c.w2 2 x * (d ^ 2 * (u + v) ^ 2 - 4 * c.C 0 * d ^ 2 - 8 * G * u * v + 4 * G * (c.C 0 + c.C x)) -
        24 * wh c.w3 2 x * (d ^ 2 - 2 * G)) : ℝ) : ℂ) := by
    have t0 : θQ c g r 0 + E.eQ j r 0 φ = g := add_zero _
    have t1 : θQ c g r 1 + E.eQ j r 1 φ = wh c.w1 0 x := add_zero _
    have t2 : θQ c g r 2 + E.eQ j r 2 φ = wh c.w2 2 x := add_zero _
    have t3 : θQ c g r 3 + E.eQ j r 3 φ = wh c.w3 2 x := add_zero _
    have t4 : θQ c g r 4 + E.eQ j r 4 φ = c.C 0 := add_zero _
    have t5 : θQ c g r 5 + E.eQ j r 5 φ = c.C x := add_zero _
    have t6 : θQ c g r 6 + E.eQ j r 6 φ = G := add_zero _
    have t7 : θQ c g r 7 + E.eQ j r 7 φ = u := zero_add _
    have t8 : θQ c g r 8 + E.eQ j r 8 φ = v := zero_add _
    have t9 : θQ c g r 9 + E.eQ j r 9 φ = d := zero_add _
    simp only [ΦQ, W33, t0, t1, t2, t3, t4, t5, t6, t7, t8, t9]
    push_cast; ring
  rw [h1, Complex.ofReal_re]
  have h2 : ‖x‖ * d = u - v := by rw [hd, mul_inv_cancel_left₀ hpos.ne']
  have h3 : ‖x‖ ^ 2 * G = c.C 0 - c.C x := by rw [hG, mul_div_cancel₀]; positivity
  have h4 : W22 u v (c.C 0) (c.C x) = ‖x‖ ^ 2 *
      (d ^ 2 * (u + v) ^ 2 - 4 * c.C 0 * d ^ 2 - 8 * G * u * v + 4 * G * (c.C 0 + c.C x)) := by
    have : ‖x‖ ^ 2 * (d ^ 2 * (u + v) ^ 2 - 4 * c.C 0 * d ^ 2 - 8 * G * u * v + 4 * G * (c.C 0 + c.C x)) =
      (‖x‖ * d) ^ 2 * (u + v) ^ 2 - 4 * c.C 0 * (‖x‖ * d) ^ 2 - 8 * (‖x‖ ^ 2 * G) * u * v +
        4 * (‖x‖ ^ 2 * G) * (c.C 0 + c.C x) := by ring
    rw [this, h2, h3, W22]; ring
  have h5 : W11 u v (c.C 0) (c.C x) = ‖x‖ ^ 2 * (d ^ 2 - 2 * G) := by
    have : ‖x‖ ^ 2 * (d ^ 2 - 2 * G) = (‖x‖ * d) ^ 2 - 2 * (‖x‖ ^ 2 * G) := by ring
    rw [this, h2, h3, W11]; ring
  rw [h4, h5]
  linear_combination (-(g ^ 2 * 8 * W33 u v (c.C 0) (c.C x))) * e1 + (g ^ 2 * 18 *
    (d ^ 2 * (u + v) ^ 2 - 4 * c.C 0 * d ^ 2 - 8 * G * u * v + 4 * G * (c.C 0 + c.C x))) * e2 +
    (g ^ 2 * 24 * (d ^ 2 - 2 * G)) * e3

/-- 系数有界。 -/
theorem θQ_adm (hL : 0 < L) {j : ℕ} {X : Finset Blk} (hX : IsPoly L j X) {c : CW} {B : ℝ} (hB : 0 ≤ B)
    (hc : c.Ok B) {g : ℝ} (hg : |g| ≤ B) : (E.SQ hL j X hX).Adm (θQ c g) B where
  meas := by
    have hm : Measurable fun r : E3 × E3 => r.1 - r.2 := measurable_fst.sub measurable_snd
    intro i
    change Fin 10 at i
    fin_cases i
    · exact measurable_const
    · exact (wh_meas hc.m1 0).comp hm
    · exact (wh_meas hc.m2 2).comp hm
    · exact (wh_meas hc.m3 2).comp hm
    · exact measurable_const
    · exact hc.Cm.comp hm
    · exact (measurable_const.sub (hc.Cm.comp hm)).div ((measurable_norm.comp hm).pow_const 2)
    · exact measurable_const
    · exact measurable_const
    · exact measurable_const
  bd := by
    show ∀ᵐ r ∂((volume : Measure (E3 × E3)).restrict (tX X)), _
    filter_upwards [ae_ne' X] with r hr
    set x := r.1 - r.2 with hx
    have hne : x ≠ 0 := fun h => hr 0 (by rw [h]; rfl)
    have hpos : 0 < ‖x‖ := norm_pos_iff.2 hne
    have hz : |(0 : ℝ)| ≤ B := by simpa using hB
    intro i
    change Fin 10 at i
    fin_cases i
    · exact hg
    · exact wh_le hB (by norm_num) hr (hc.s1 x) (hc.l1 x hne)
    · exact wh_le hB (by norm_num) hr (hc.s2 x) (hc.l2 x hne)
    · exact wh_le hB (by norm_num) hr (hc.s3 x) (hc.l3 x hne)
    · exact hc.C_le 0
    · exact hc.C_le x
    · show |(c.C 0 - c.C x) / ‖x‖ ^ 2| ≤ B
      rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ ‖x‖ ^ 2), div_le_iff₀ (by positivity)]
      exact hc.C_sub x
    · exact hz
    · exact hz
    · exact hz

/-- 系数之差。 -/
theorem θQ_near (hL : 0 < L) {j : ℕ} {X : Finset Blk} (hX : IsPoly L j X) {c c' : CW} {B δ : ℝ} (hδ : 0 ≤ δ)
    (hc : c.Ok B) (hc' : c'.Ok B) (hn : c.Nr c' δ) {g g' : ℝ} (hg : |g - g'| ≤ δ) :
    ∀ᵐ r ∂(E.SQ hL j X hX).m, ∀ i, |θQ c g r i - θQ c' g' r i| ≤ δ := by
  show ∀ᵐ r ∂((volume : Measure (E3 × E3)).restrict (tX X)), _
  filter_upwards [ae_ne' X] with r hr
  set x := r.1 - r.2 with hx
  have hne : x ≠ 0 := fun h => hr 0 (by rw [h]; rfl)
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hne
  have hz : |(0 : ℝ) - 0| ≤ δ := by simpa using hδ
  have hw : ∀ {w w' : E3 → ℝ} {m : ℕ} {s : ℝ}, s - m ≤ 11 / 4 → (1 ≤ ‖x‖ → w x = 0) → (1 ≤ ‖x‖ → w' x = 0) →
      |w x - w' x| ≤ δ * ‖x‖ ^ (-s) → |wh w m x - wh w' m x| ≤ δ := by
    intro w w' m s hs h1 h2 h3
    have h4 : wh w m x - wh w' m x = wh (fun y => w y - w' y) m x := by rw [wh, wh, wh]; ring
    rw [h4]
    exact wh_le hδ hs hr (fun h => by rw [h1 h, h2 h, sub_zero]) h3
  intro i
  change Fin 10 at i
  fin_cases i
  · exact hg
  · exact hw (by norm_num) (hc.s1 x) (hc'.s1 x) (hn.l1 x hne)
  · exact hw (by norm_num) (hc.s2 x) (hc'.s2 x) (hn.l2 x hne)
  · exact hw (by norm_num) (hc.s3 x) (hc'.s3 x) (hn.l3 x hne)
  · exact hn.C_le 0
  · exact hn.C_le x
  · show |(c.C 0 - c.C x) / ‖x‖ ^ 2 - (c'.C 0 - c'.C x) / ‖x‖ ^ 2| ≤ δ
    rw [← sub_div, abs_div, abs_of_nonneg (by positivity : 0 ≤ ‖x‖ ^ 2), div_le_iff₀ (by positivity)]
    exact hn.C_sub x
  · exact hz
  · exact hz
  · exact hz

end FSp

end Flow

end ConformalPhi4
