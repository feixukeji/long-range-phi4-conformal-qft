/-
引理 15.9(b)，水平 0：竞争者的场的四次方的积分，(15.15) 与 (15.17)。

`∫_S Φ'⁴ ≤ 64 ∫_S a⁴Φ⁴ + C (ϱ⁴|S| + Σ_c w^{-4} L^{-3i} ω_c⁴ + Σ_c (ω^G_c)⁶ 1_{ω^G_c > ϱ} + Σ_P t^{-7} b_P⁴)`，
第一个和取遍过渡区的胞腔。
-/
import ConformalPhi4.CompetNew

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD

lemma four4 (a b c d : ℝ) : (a + b + c + d) ^ 4 ≤ 64 * (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) := by
  have h2 : ∀ x y : ℝ, (x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := fun x y => by
    nlinarith [sq_nonneg (x - y), sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (x + y), sq_nonneg ((x - y) ^ 2), mul_nonneg (sq_nonneg (x - y)) (sq_nonneg (x + y)),
      mul_nonneg (sq_nonneg (x - y)) (sq_nonneg (x - y))]
  have h3 := h2 (a + b) (c + d); have h4 := h2 a b; have h5 := h2 c d
  calc _ = ((a + b) + (c + d)) ^ 4 := by ring
    _ ≤ _ := by linarith

/-- 带权的四次 Hölder 不等式。 -/
lemma holder4 {ι : Type*} (s : Finset ι) (f β : ι → ℝ) (hβ : ∀ i ∈ s, 0 < β i) {B : ℝ} (hB : ∑ i ∈ s, β i ≤ B) :
    (∑ i ∈ s, f i) ^ 4 ≤ B ^ 3 * ∑ i ∈ s, (β i)⁻¹ ^ 3 * f i ^ 4 := by
  have hB0 : 0 ≤ B := (Finset.sum_nonneg fun i hi => (hβ i hi).le).trans hB
  have h1 : (∑ i ∈ s, f i) ^ 2 ≤ (∑ i ∈ s, β i) * ∑ i ∈ s, (β i)⁻¹ * f i ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul s (fun i hi => (hβ i hi).le) (fun i hi => mul_nonneg (inv_nonneg.2 (hβ i hi).le) (sq_nonneg _))
      fun i hi => by have := (hβ i hi).ne'; field_simp
  have h2 : (∑ i ∈ s, (β i)⁻¹ * f i ^ 2) ^ 2 ≤ (∑ i ∈ s, β i) * ∑ i ∈ s, (β i)⁻¹ ^ 3 * f i ^ 4 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul s (fun i hi => (hβ i hi).le) (fun i hi => mul_nonneg (pow_nonneg (inv_nonneg.2 (hβ i hi).le) 3) (by positivity))
      fun i hi => by have := (hβ i hi).ne'; field_simp
  have h3 : 0 ≤ ∑ i ∈ s, (β i)⁻¹ * f i ^ 2 := Finset.sum_nonneg fun i hi => mul_nonneg (inv_nonneg.2 (hβ i hi).le) (sq_nonneg _)
  have h4 : 0 ≤ ∑ i ∈ s, (β i)⁻¹ ^ 3 * f i ^ 4 := Finset.sum_nonneg fun i hi => mul_nonneg (pow_nonneg (inv_nonneg.2 (hβ i hi).le) 3) (by positivity)
  set P := ∑ i ∈ s, (β i)⁻¹ * f i ^ 2
  set R := ∑ i ∈ s, (β i)⁻¹ ^ 3 * f i ^ 4
  have h5 : (∑ i ∈ s, f i) ^ 2 ≤ B * P := h1.trans (mul_le_mul_of_nonneg_right hB h3)
  have h6 : P ^ 2 ≤ B * R := h2.trans (mul_le_mul_of_nonneg_right hB h4)
  calc (∑ i ∈ s, f i) ^ 4 = ((∑ i ∈ s, f i) ^ 2) ^ 2 := by ring
    _ ≤ (B * P) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h5 2
    _ = B ^ 2 * P ^ 2 := by ring
    _ ≤ B ^ 2 * (B * R) := mul_le_mul_of_nonneg_left h6 (sq_nonneg _)
    _ = _ := by ring

lemma int4 {Y : Set E3} (hv : volume Y ≠ ⊤) {f g h : E3 → ℝ} (hf : IntegrableOn f Y) (hg : IntegrableOn g Y) (hh : IntegrableOn h Y) (k z : ℝ) :
    ∫ x in Y, 64 * (f x + k + z * g x + z * h x) = 64 * ((∫ x in Y, f x) + (volume Y).toReal * k + z * (∫ x in Y, g x) + z * ∫ x in Y, h x) := by
  have c1 : IntegrableOn (fun _ : E3 => k) Y := integrableOn_const hv
  have h1 : ∫ x in Y, (f x + k) = (∫ x in Y, f x) + (volume Y).toReal * k := by
    refine (integral_add hf c1).trans ?_
    rw [setIntegral_const, smul_eq_mul]; rfl
  have h2 : ∫ x in Y, (f x + k + z * g x) = (∫ x in Y, (f x + k)) + z * ∫ x in Y, g x := by
    refine (integral_add (hf.add c1) (hg.const_mul z)).trans ?_
    rw [integral_const_mul]; rfl
  have h3 : ∫ x in Y, (f x + k + z * g x + z * h x) = (∫ x in Y, (f x + k + z * g x)) + z * ∫ x in Y, h x := by
    refine (integral_add ((hf.add c1).add (hg.const_mul z)) (hh.const_mul z)).trans ?_
    rw [integral_const_mul]; rfl
  rw [integral_const_mul, h3, h2, h1]

/-- 闭方体的体积。 -/
lemma box_vol (z : Fin 3 → ℝ) {d : ℝ} (hd : 0 ≤ d) : volume {x : E3 | ∀ k, |x k - z k| ≤ d} = ENNReal.ofReal ((2 * d) ^ 3) := by
  have : {x : E3 | ∀ k, |x k - z k| ≤ d} = Set.pi univ fun k => Icc (z k - d) (z k + d) := by
    ext x; simp only [mem_setOf_eq, Set.mem_pi, mem_univ, true_implies, Set.mem_Icc]
    exact forall_congr' fun k => by rw [abs_le]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [this, volume_pi_pi]
  have h : ∀ k : Fin 3, volume (Icc (z k - d) (z k + d)) = ENNReal.ofReal (2 * d) := fun k => by rw [Real.volume_Icc]; congr 1; ring
  simp only [h]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity)]

/-- 支在各个方体上的阶梯函数之和的四次方的积分。 -/
lemma L4box {ι : Type*} (s : Finset ι) (z : ι → Fin 3 → ℝ) (d : ι → ℝ) (hd : ∀ i ∈ s, 0 ≤ d i) (f β : ι → ℝ) (hβ : ∀ i ∈ s, 0 < β i) {B : ℝ}
    (hB : ∀ x : E3, ∑ i ∈ s, {x : E3 | ∀ k, |x k - z i k| ≤ d i}.indicator (fun _ => β i) x ≤ B) :
    Integrable (fun x : E3 => (∑ i ∈ s, {x : E3 | ∀ k, |x k - z i k| ≤ d i}.indicator (fun _ => f i) x) ^ 4) ∧
    ∫ x : E3, (∑ i ∈ s, {x : E3 | ∀ k, |x k - z i k| ≤ d i}.indicator (fun _ => f i) x) ^ 4 ≤ B ^ 3 * ∑ i ∈ s, (β i)⁻¹ ^ 3 * f i ^ 4 * (2 * d i) ^ 3 := by
  classical
  set U : ι → Set E3 := fun i => {x : E3 | ∀ k, |x k - z i k| ≤ d i} with hU
  have hUm : ∀ i, MeasurableSet (U i) := fun i => (closed_box (z i) (d i)).measurableSet
  have hUv : ∀ i ∈ s, volume (U i) = ENNReal.ofReal ((2 * d i) ^ 3) := fun i hi => box_vol (z i) (hd i hi)
  have hp : ∀ x : E3, (∑ i ∈ s, (U i).indicator (fun _ => f i) x) ^ 4 ≤ ∑ i ∈ s, (U i).indicator (fun _ => B ^ 3 * ((β i)⁻¹ ^ 3 * f i ^ 4)) x := fun x => by
    have h1 : ∀ g : ι → ℝ, ∑ i ∈ s, (U i).indicator (fun _ => g i) x = ∑ i ∈ s.filter (fun i => x ∈ U i), g i := fun g => by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ => by simp only [Set.indicator_apply]
    have h2 := hB x
    rw [h1] at h2 ⊢
    rw [h1, ← Finset.mul_sum]
    exact holder4 _ _ _ (fun i hi => hβ i (Finset.mem_filter.1 hi).1) h2
  have hi : ∀ i ∈ s, ∀ v : ℝ, Integrable ((U i).indicator fun _ : E3 => v) := fun i hi v =>
    (integrable_indicator_iff (hUm i)).2 (integrableOn_const (by rw [hUv i hi]; exact ENNReal.ofReal_ne_top))
  have hI := integrable_finsetSum s fun i h => hi i h (B ^ 3 * ((β i)⁻¹ ^ 3 * f i ^ 4))
  have hm : Measurable fun x : E3 => (∑ i ∈ s, (U i).indicator (fun _ => f i) x) ^ 4 :=
    (Finset.measurable_sum _ fun i _ => measurable_const.indicator (hUm i)).pow_const 4
  have hI4 : Integrable fun x : E3 => (∑ i ∈ s, (U i).indicator (fun _ => f i) x) ^ 4 :=
    hI.mono' hm.aestronglyMeasurable (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hp x)
  refine ⟨hI4, (integral_mono hI4 hI hp).trans (le_of_eq ?_)⟩
  rw [integral_finsetSum _ fun i h => hi i h _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i h => ?_
  rw [integral_indicator_const _ (hUm i), Measure.real, hUv i h, ENNReal.toReal_ofReal (by have := hd i h; positivity), smul_eq_mul]
  ring

namespace Cpt

variable {A : Alg} {T : A.Sta} {X : Cpt A T}

open Classical in
section

variable {N : ℕ} {w ϱ Ce : ℝ} {bQ : Blk → ℝ} (O : X.Ok N w ϱ Ce bQ)
variable {S : Strat A.C} {σ : A.C → Yc}

/-- `c` 在过渡区：`a` 在 `Bc` 上不是常数。 -/
def Rg (X : Cpt A T) (c : Blk) : Prop := ∃ y ∈ Bc A.L c, (X.a : E3 → ℝ) y ≠ (X.a : E3 → ℝ) (ct A.L c)

lemma Fc_zero {c : Blk} (h : ¬ X.Rg c) (ξ : Xc) : X.Fc c ξ = 0 := by
  ext y
  show ((X.a : E3 → ℝ) (ct A.L c) * 1 - (X.a : E3 → ℝ) y) * (X.D.Ic A.L c ξ : E3 → ℝ) y = 0
  by_cases hy : y ∈ Bc A.L c
  · have : (X.a : E3 → ℝ) y = (X.a : E3 → ℝ) (ct A.L c) := by by_contra h1; exact h ⟨y, hy, h1⟩
    rw [this]; ring
  · rw [X.D.Ic_supp A.odd.pos c ξ hy, mul_zero]

lemma it_zero (i q : ℕ) : X.D.it A.L i q 0 = 0 := by
  have h := X.D.it_bd (L := A.L) i (n := 0) (A := 0) (lam := 0) (f := 0) le_rfl le_rfl (Bdd.zero le_rfl le_rfl) q
  ext x
  have := h [] le_rfl x (mem_univ _)
  simpa using this

/-- 大的涨落。 -/
noncomputable def hG (X : Cpt A T) (N : ℕ) (ϱ : ℝ) (c : A.C) (y : Yc) : ℝ :=
  if ϱ * (A.L : ℝ) ^ (1 / 2 * (c.1.lev : ℝ)) < X.D.om A.L (N + 2) c.1 y.2 then uu A.L c.1 ^ (-X.D.Δ) * X.D.om A.L (N + 2) c.1 y.2 else 0

/-- 补偿不完的部分。 -/
noncomputable def hF (X : Cpt A T) (N : ℕ) (w : ℝ) (c : A.C) (y : Yc) : ℝ :=
  if X.Rg c.1 then w⁻¹ * ((A.L : ℝ) ^ (-(3 / 2) : ℝ) / 2) ^ c.1.lev * X.D.om A.L (N + 2) c.1 y.1 else 0

/-- 最粗的场补偿不完的部分。 -/
noncomputable def hP (X : Cpt A T) (bQ : Blk → ℝ) (P : Blk) : ℝ :=
  if X.FQ P ≠ 0 then ((A.L : ℝ) ^ A.J) ^ (-(5 / 2) : ℝ) * bQ P else 0

lemma hG_nonneg (N : ℕ) (ϱ : ℝ) (c : A.C) (y : Yc) : 0 ≤ X.hG N ϱ c y := by
  unfold hG; split_ifs
  · exact mul_nonneg (by have := Lpos (A := A); positivity) (X.D.om_nonneg _ _ _)
  · exact le_rfl

include O in
lemma Ok.hF_nonneg (c : A.C) (y : Yc) : 0 ≤ X.hF N w c y := by
  have := O.w0; have := Lpos (A := A); have := X.D.om_nonneg (L := A.L) (N + 2) c.1 y.1
  unfold hF; split_ifs <;> positivity

include O in
lemma Ok.hP_nonneg (P : Blk) : 0 ≤ X.hP bQ P := by
  have := Lpos (A := A); have := O.bQ0 P
  unfold hP; split_ifs <;> positivity

include O in
lemma Ok.K_num (i : ℕ) : uu A.L ⟨i, 0⟩ ^ (1 - X.D.Δ) * (X.D.Kρ ^ i * ((A.L : ℝ) ^ i)⁻¹ ^ 2) ≤ ((A.L : ℝ) ^ (-(3 / 2) : ℝ) / 2) ^ i := by
  have hL := Lpos (A := A)
  have hL1 : (1 : ℝ) ≤ A.L := by have := L180 (A := A); linarith
  have hK := X.D.Kρ_ge
  have h2 := O.K_le
  have hΔ := O.Δ1
  have e : uu A.L ⟨i, 0⟩ ^ (1 - X.D.Δ) * (X.D.Kρ ^ i * ((A.L : ℝ) ^ i)⁻¹ ^ 2) = ((A.L : ℝ) ^ (1 - X.D.Δ) * (X.D.Kρ * (A.L : ℝ)⁻¹ ^ 2)) ^ i := by
    show ((A.L : ℝ) ^ i) ^ (1 - X.D.Δ) * _ = _
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (A.L : ℝ) i, ← Real.rpow_mul hL.le, mul_comm (i : ℝ), Real.rpow_mul hL.le, Real.rpow_natCast, inv_pow]
    rw [Real.rpow_natCast]; ring
  rw [e]
  refine pow_le_pow_left₀ (by positivity) ?_ i
  have h3 : (A.L : ℝ)⁻¹ ^ 2 = (A.L : ℝ) ^ (-2 : ℝ) := by rw [Real.rpow_neg hL.le, inv_pow]; norm_num
  rw [h3]
  calc _ ≤ (A.L : ℝ) ^ (1 - X.D.Δ) * ((A.L : ℝ) ^ (1 / 5 : ℝ) / 2 * (A.L : ℝ) ^ (-2 : ℝ)) := by gcongr
    _ = (A.L : ℝ) ^ (1 - X.D.Δ + 1 / 5 + -2) / 2 := by rw [Real.rpow_add hL, Real.rpow_add hL]; ring
    _ ≤ _ := div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by norm_num)

/-- 水平 0 的常数。 -/
noncomputable def CZ (n1 Ce : ℝ) (L N : ℕ) : ℝ := (3 * (L : ℝ)) ^ 3 * (288 * n1 * Ce * (L : ℝ) ^ 2 * 4 ^ N) + 8 * (L : ℝ) ^ 3 * (L : ℝ) ^ 2 * (3 * 2 ^ N + 108 * n1 * 2 ^ N) +
  108 * n1 * 2 ^ N * (L : ℝ) ^ 3 + 3 * 2 ^ N + 288 * n1 * Ce * (L : ℝ) ^ 2 * 4 ^ N + 8 * (L : ℝ) ^ 3 * (L : ℝ) ^ 2

include O in
/-- 每层碰到一点的胞腔对应的衰减的和（`k = 0`）。 -/
lemma Ok.sum_zero (E : Finset A.C) (x : E3) (f : A.C → ℝ) {H : ℝ} (hH : 0 ≤ H) (h0 : ∀ c ∈ E, x ∉ Sq A.L c.1 → f c = 0)
    (h1 : ∀ c ∈ E, x ∈ Sq A.L c.1 → |f c| ≤ H * ((uu A.L c.1) ^ (-X.D.Δ) * (A.L : ℝ) ^ (1 / 2 * (c.1.lev : ℝ)))) :
    |∑ c ∈ E, f c| ≤ 8 * (A.L : ℝ) ^ 3 * (A.L : ℝ) ^ 2 * H := by
  have hL := Lpos (A := A)
  have hΔ := O.Δ1
  have h5 : (A.L : ℝ) ^ X.D.Δ ≤ (A.L : ℝ) ^ 2 := Le_le (A := A) (by have := X.D.hΔ'; push_cast; linarith)
  refine (O.sum_lev E x f (fun i => H * (A.L : ℝ) ^ X.D.Δ * if 0 ≤ i + 1 then (7 / 8 : ℝ) ^ (i + 1 - 0) else 0) (fun i => by positivity) h0 fun c hc h => ?_).trans ?_
  · refine (h1 c hc h).trans ?_
    rw [if_pos (by omega), mul_assoc]
    have := geo A.large (k := 0) (i := c.1.lev) (by omega) (e := X.D.Δ) (s := 1 / 2) (by norm_num) (by linarith)
    rw [pow_zero, Real.one_rpow, one_mul, Nat.sub_zero] at this
    exact mul_le_mul_of_nonneg_left this hH
  · rw [← Finset.mul_sum]
    have := geo_sum 0 A.J
    calc _ ≤ (A.L : ℝ) ^ 3 * (H * (A.L : ℝ) ^ 2 * 8) := by gcongr
      _ = _ := by ring

/-- 支在 `Sq c` 上的阶梯函数。 -/
noncomputable def bump (S : Strat A.C) (σ : A.C → Yc) (f : A.C → ℝ) (x : E3) : ℝ := ∑ c ∈ Ef S σ, (Sq A.L c.1).indicator (fun _ => f c) x

/-- `P` 的邻域。 -/
def Nb (A : Alg) (P : Blk) : Set E3 := {x : E3 | ∀ k, |x k - (ctr A.L P k : ℝ)| ≤ (A.L : ℝ) ^ A.J + (A.L : ℝ) ^ (A.J + 1)}

lemma cnt_Nb (x : E3) : (((T.Cs.filter fun P => x ∈ Nb A P).card : ℕ) : ℝ) ≤ (3 * (A.L : ℝ)) ^ 3 := by
  have h : (T.Cs.filter fun P => x ∈ Nb A P) = T.Cs.filter fun P => ∀ k, |x k - ctr A.L P k| ≤ (A.L : ℝ) ^ A.J + (A.L : ℝ) ^ (A.J + 1) := by
    ext P; simp only [Finset.mem_filter]; exact Iff.rfl
  rw [h]; exact cnt_Cs x

/-- 支在 `P` 的邻域上的阶梯函数。 -/
noncomputable def bumpP (T : A.Sta) (f : Blk → ℝ) (x : E3) : ℝ :=
  ∑ P ∈ T.Cs, (Nb A P).indicator (fun _ => f P) x

include O in
/-- 备用噪声的场，逐点。 -/
theorem Ok.PhiG_zero (x : E3) : |(X.PhiG S σ : E3 → ℝ) x| ≤ CZ (n1 X.D.ρ) Ce A.L N * ϱ + bump S σ (fun c => X.hG N ϱ c (σ c)) x := by
  have hL := Lpos (A := A)
  have hϱ := O.ϱ1
  have hn := X.D.n1ρ_ge
  have hC := O.Ce1
  have h1 : (X.PhiG S σ : E3 → ℝ) x = ∑ c ∈ Ef S σ, (if ϱ * (A.L : ℝ) ^ (1 / 2 * (c.1.lev : ℝ)) < X.D.om A.L (N + 2) c.1 (σ c).2 then 0 else (X.D.Ic A.L c.1 (σ c).2 : E3 → ℝ) x) +
      ∑ c ∈ Ef S σ, (if ϱ * (A.L : ℝ) ^ (1 / 2 * (c.1.lev : ℝ)) < X.D.om A.L (N + 2) c.1 (σ c).2 then (X.D.Ic A.L c.1 (σ c).2 : E3 → ℝ) x else 0) := by
    rw [PhiG, sm_sum_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by split_ifs <;> simp
  have hpt : ∀ c : A.C, |(X.D.Ic A.L c.1 (σ c).2 : E3 → ℝ) x| ≤ uu A.L c.1 ^ (-X.D.Δ) * X.D.om A.L (N + 2) c.1 (σ c).2 := fun c => by
    have := X.D.om_bd A.odd.pos (N + 2) c.1 (σ c).2 [] (by simp) x (mem_univ _); simpa using this
  have hs : ∀ c : A.C, x ∉ Sq A.L c.1 → (X.D.Ic A.L c.1 (σ c).2 : E3 → ℝ) x = 0 := fun c h => X.D.Ic_supp A.odd.pos c.1 _ fun h' => h (Bc_Sq _ h')
  rw [h1]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (O.sum_zero (Ef S σ) x _ (H := ϱ) (by linarith) (fun c _ h => by rw [hs c h, ite_self]) fun c _ _ => ?_).trans ?_
    · split_ifs with h
      · rw [abs_zero]; positivity
      · refine (hpt c).trans ?_
        calc _ ≤ uu A.L c.1 ^ (-X.D.Δ) * (ϱ * (A.L : ℝ) ^ (1 / 2 * (c.1.lev : ℝ))) := mul_le_mul_of_nonneg_left (not_lt.1 h) (by positivity)
          _ = _ := by ring
    · unfold CZ
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      have : 0 ≤ (3 * (A.L : ℝ)) ^ 3 * (288 * n1 X.D.ρ * Ce * (A.L : ℝ) ^ 2 * 4 ^ N) + 8 * (A.L : ℝ) ^ 3 * (A.L : ℝ) ^ 2 * (3 * 2 ^ N + 108 * n1 X.D.ρ * 2 ^ N) +
        108 * n1 X.D.ρ * 2 ^ N * (A.L : ℝ) ^ 3 + 3 * 2 ^ N + 288 * n1 X.D.ρ * Ce * (A.L : ℝ) ^ 2 * 4 ^ N := by positivity
      linarith
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    by_cases hx : x ∈ Sq A.L c.1
    · rw [indicator_of_mem hx]; simp only [hG]
      split_ifs
      · exact hpt c
      · rw [abs_zero]
    · rw [indicator_of_notMem hx, hs c hx, ite_self, abs_zero]

include O in
/-- **余项，逐点。** -/
theorem Ok.Er_zero (x : E3) : |(X.Er S σ : E3 → ℝ) x| ≤ CZ (n1 X.D.ρ) Ce A.L N * ϱ + CZ (n1 X.D.ρ) Ce A.L N * bump S σ (fun c => X.hG N ϱ c (σ c)) x +
    CZ (n1 X.D.ρ) Ce A.L N * bump S σ (fun c => X.hF N w c (σ c)) x + CZ (n1 X.D.ρ) Ce A.L N * bumpP T (X.hP bQ) x := by
  have hL := Lpos (A := A)
  have hL1 := L180 (A := A)
  have hϱ := O.ϱ1
  have hw := O.w0
  have hn := X.D.n1ρ_ge
  have hK := X.D.Kρ_ge
  have hC := O.Ce1
  have hΔ := O.Δ1
  have i1 : ∀ f : A.C → ℝ, (∀ c, 0 ≤ f c) → 0 ≤ bump S σ f x := fun f hf => Finset.sum_nonneg fun c _ => indicator_nonneg (fun _ _ => hf c) x
  have i2 : 0 ≤ bumpP T (X.hP bQ) x := Finset.sum_nonneg fun P _ => indicator_nonneg (fun _ _ => O.hP_nonneg P) x
  -- 换位误差
  have hG1 : |∑ c ∈ Ef S σ, (X.Gc c.1 (σ c).2 : E3 → ℝ) x| ≤ 8 * (A.L : ℝ) ^ 3 * (A.L : ℝ) ^ 2 * (3 * 2 ^ N * ϱ) + 3 * 2 ^ N * bump S σ (fun c => X.hG N ϱ c (σ c)) x := by
    have hpt : ∀ c : A.C, |(X.Gc c.1 (σ c).2 : E3 → ℝ) x| ≤ 3 * 2 ^ N * (uu A.L c.1 ^ (-X.D.Δ) * X.D.om A.L (N + 2) c.1 (σ c).2) := fun c => by
      have := O.Gc_le (l := []) (by simp) c (σ c).2 x; simpa using this
    have h1 : ∑ c ∈ Ef S σ, (X.Gc c.1 (σ c).2 : E3 → ℝ) x = ∑ c ∈ Ef S σ, (if ϱ * (A.L : ℝ) ^ (1 / 2 * (c.1.lev : ℝ)) < X.D.om A.L (N + 2) c.1 (σ c).2 then 0 else (X.Gc c.1 (σ c).2 : E3 → ℝ) x) +
        ∑ c ∈ Ef S σ, (if ϱ * (A.L : ℝ) ^ (1 / 2 * (c.1.lev : ℝ)) < X.D.om A.L (N + 2) c.1 (σ c).2 then (X.Gc c.1 (σ c).2 : E3 → ℝ) x else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by split_ifs <;> simp
    rw [h1]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine O.sum_zero (Ef S σ) x _ (H := 3 * 2 ^ N * ϱ) (by positivity) (fun c _ h => by rw [Gc_supp _ h, ite_self]) fun c _ _ => ?_
      split_ifs with h
      · rw [abs_zero]; positivity
      · refine (hpt c).trans ?_
        calc _ ≤ 3 * 2 ^ N * (uu A.L c.1 ^ (-X.D.Δ) * (ϱ * (A.L : ℝ) ^ (1 / 2 * (c.1.lev : ℝ)))) := by
              have := not_lt.1 h; gcongr
          _ = _ := by ring
    · rw [bump, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
      by_cases hx : x ∈ Sq A.L c.1
      · rw [indicator_of_mem hx]; simp only [hG]
        split_ifs
        · exact hpt c
        · rw [abs_zero, mul_zero]
      · rw [indicator_of_notMem hx, Gc_supp _ hx, ite_self, abs_zero, mul_zero]
  -- 胞腔的余项
  have hF1 : |∑ c ∈ Ef S σ, (X.D.it A.L c.1.lev (mc c (σ c)) (X.Fc c.1 (σ c).1) : E3 → ℝ) x| ≤
      8 * (A.L : ℝ) ^ 3 * (A.L : ℝ) ^ 2 * (108 * n1 X.D.ρ * 2 ^ N * ϱ) + 108 * n1 X.D.ρ * 2 ^ N * (A.L : ℝ) ^ 3 * bump S σ (fun c => X.hF N w c (σ c)) x := by
    set R : A.C → ℝ := fun c => (X.D.it A.L c.1.lev (mc c (σ c)) (X.Fc c.1 (σ c).1) : E3 → ℝ) x with hR
    have hpt : ∀ c : A.C, |R c| ≤ 108 * n1 X.D.ρ * 2 ^ N * ((A.L : ℝ) ^ (c.1.lev + 1) / w) *
        (uu A.L c.1 ^ (-X.D.Δ) * (X.D.Kρ ^ mc c (σ c) * ((A.L : ℝ) ^ mc c (σ c))⁻¹ ^ 2) * X.D.om A.L (N + 2) c.1 (σ c).1) := fun c => by
      have := O.Rc_le (l := []) (by simp) c (σ c) x; simpa using this
    have h1 : ∑ c ∈ Ef S σ, R c = ∑ c ∈ Ef S σ, (if mc c (σ c) = A.p c.1 (σ c) then R c else 0) + ∑ c ∈ Ef S σ, (if mc c (σ c) = A.p c.1 (σ c) then 0 else R c) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by split_ifs <;> simp
    have h0 : ∀ c : A.C, x ∉ Sq A.L c.1 → R c = 0 := fun c h => Rc_supp _ h
    rw [h1]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine O.sum_zero (Ef S σ) x _ (H := 108 * n1 X.D.ρ * 2 ^ N * ϱ) (by positivity) (fun c _ h => by rw [h0 c h, ite_self]) fun c _ _ => ?_
      split_ifs with h
      · refine (hpt c).trans ?_
        have h4 := O.om1 c.1 c.2 (σ c)
        have h5 := O.res_num (A.p c.1 (σ c))
        have h6 := O.w_ratio c
        have h7 := X.D.om_nonneg (L := A.L) (N + 2) c.1 (σ c).1
        have h8 : (1 : ℝ) ≤ (A.L : ℝ) ^ (1 / 2 * (c.1.lev : ℝ)) := Real.one_le_rpow (by linarith) (by positivity)
        rw [h]
        set m := A.p c.1 (σ c) with hm
        calc _ ≤ 108 * n1 X.D.ρ * 2 ^ N * 1 * (uu A.L c.1 ^ (-X.D.Δ) * (X.D.Kρ ^ m * ((A.L : ℝ) ^ m)⁻¹ ^ 2) * (ϱ * (A.L : ℝ) ^ (5 / 3 * (m : ℝ)))) := by gcongr
          _ = 108 * n1 X.D.ρ * 2 ^ N * ϱ * uu A.L c.1 ^ (-X.D.Δ) * (X.D.Kρ ^ m * ((A.L : ℝ) ^ m)⁻¹ ^ 2 * (A.L : ℝ) ^ (5 / 3 * (m : ℝ))) := by ring
          _ ≤ 108 * n1 X.D.ρ * 2 ^ N * ϱ * uu A.L c.1 ^ (-X.D.Δ) * (A.L : ℝ) ^ (1 / 2 * (c.1.lev : ℝ)) := by gcongr; exact h5.trans h8
          _ = _ := by ring
      · rw [abs_zero]; positivity
    · rw [bump, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
      by_cases hx : x ∈ Sq A.L c.1
      · rw [indicator_of_mem hx]
        split_ifs with h
        · rw [abs_zero]; exact mul_nonneg (by positivity) (O.hF_nonneg c _)
        · unfold hF
          split_ifs with h9
          · refine (hpt c).trans ?_
            have hm : mc c (σ c) = c.1.lev - 1 := by unfold mc at h ⊢; omega
            have h7 := X.D.om_nonneg (L := A.L) (N + 2) c.1 (σ c).1
            have h10 : X.D.Kρ ^ mc c (σ c) * ((A.L : ℝ) ^ mc c (σ c))⁻¹ ^ 2 ≤ (A.L : ℝ) ^ 2 * (X.D.Kρ ^ c.1.lev * ((A.L : ℝ) ^ c.1.lev)⁻¹ ^ 2) := by
              rw [hm]
              rcases Nat.eq_zero_or_pos c.1.lev with h11 | h11
              · rw [h11]; simp only [Nat.zero_sub, pow_zero, inv_one, one_pow, mul_one]; nlinarith
              · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' h11
                rw [hj, Nat.add_sub_cancel, pow_succ X.D.Kρ j, pow_succ (A.L : ℝ) j]
                have e : (A.L : ℝ) ^ 2 * (X.D.Kρ ^ j * X.D.Kρ * ((A.L : ℝ) ^ j * A.L)⁻¹ ^ 2) = X.D.Kρ * (X.D.Kρ ^ j * ((A.L : ℝ) ^ j)⁻¹ ^ 2) := by field_simp
                rw [e]
                have : 0 ≤ X.D.Kρ ^ j * ((A.L : ℝ) ^ j)⁻¹ ^ 2 := by positivity
                nlinarith
            have h12 := O.K_num c.1.lev
            have hu : (0 : ℝ) < uu A.L c.1 := by positivity
            have e2 : uu A.L c.1 ^ (1 - X.D.Δ) = uu A.L c.1 * uu A.L c.1 ^ (-X.D.Δ) := by rw [sub_eq_add_neg, Real.rpow_add hu, Real.rpow_one]
            have h12' : uu A.L c.1 * uu A.L c.1 ^ (-X.D.Δ) * (X.D.Kρ ^ c.1.lev * ((A.L : ℝ) ^ c.1.lev)⁻¹ ^ 2) ≤ ((A.L : ℝ) ^ (-(3 / 2) : ℝ) / 2) ^ c.1.lev := by
              rw [← e2]; exact h12
            calc _ ≤ 108 * n1 X.D.ρ * 2 ^ N * ((A.L : ℝ) ^ (c.1.lev + 1) / w) *
                  (uu A.L c.1 ^ (-X.D.Δ) * ((A.L : ℝ) ^ 2 * (X.D.Kρ ^ c.1.lev * ((A.L : ℝ) ^ c.1.lev)⁻¹ ^ 2)) * X.D.om A.L (N + 2) c.1 (σ c).1) := by gcongr
              _ = 108 * n1 X.D.ρ * 2 ^ N * (A.L : ℝ) ^ 3 * (w⁻¹ * (uu A.L c.1 * uu A.L c.1 ^ (-X.D.Δ) * (X.D.Kρ ^ c.1.lev * ((A.L : ℝ) ^ c.1.lev)⁻¹ ^ 2)) *
                    X.D.om A.L (N + 2) c.1 (σ c).1) := by simp only [uu]; rw [pow_succ]; field_simp
              _ ≤ 108 * n1 X.D.ρ * 2 ^ N * (A.L : ℝ) ^ 3 * (w⁻¹ * (((A.L : ℝ) ^ (-(3 / 2) : ℝ) / 2) ^ c.1.lev) * X.D.om A.L (N + 2) c.1 (σ c).1) := by gcongr
          · have : R c = 0 := by simp only [hR]; rw [Fc_zero h9, it_zero]; rfl
            rw [this, abs_zero, mul_zero]
      · rw [indicator_of_notMem hx, h0 c hx, ite_self, abs_zero, mul_zero]
  -- 最粗的场的余项
  have hP1 : |∑ P ∈ T.Cs, (X.D.it A.L (A.J + 1) (mQ T P) (X.FQ P) : E3 → ℝ) x| ≤
      (3 * (A.L : ℝ)) ^ 3 * (288 * n1 X.D.ρ * Ce * (A.L : ℝ) ^ 2 * 4 ^ N * ϱ) + 288 * n1 X.D.ρ * Ce * (A.L : ℝ) ^ 2 * 4 ^ N * bumpP T (X.hP bQ) x := by
    have hpt : ∀ P ∈ T.Cs, |(X.D.it A.L (A.J + 1) (mQ T P) (X.FQ P) : E3 → ℝ) x| ≤ 288 * n1 X.D.ρ * Ce * (A.L : ℝ) ^ 2 * 4 ^ N *
        (((A.L : ℝ) ^ A.J) ^ (-X.D.Δ) * (X.D.Kρ ^ mQ T P * ((A.L : ℝ) ^ mQ T P)⁻¹ ^ 2) * bQ P) := fun P hP => by
      have := O.RQ_le (l := []) (by simp) hP x; simpa using this
    have h2 : ∀ P ∈ T.Cs, |(X.D.it A.L (A.J + 1) (mQ T P) (X.FQ P) : E3 → ℝ) x| ≤
        (if x ∈ Nb A P then 288 * n1 X.D.ρ * Ce * (A.L : ℝ) ^ 2 * 4 ^ N * ϱ else 0) +
        288 * n1 X.D.ρ * Ce * (A.L : ℝ) ^ 2 * 4 ^ N * (Nb A P).indicator (fun _ => X.hP bQ P) x := by
      intro P hP
      have hb := O.bQ0 P
      by_cases hx : x ∈ Nb A P
      · rw [if_pos hx, indicator_of_mem hx]
        by_cases h3 : X.FQ P = 0
        · rw [h3, it_zero]
          show |(0 : ℝ)| ≤ _
          rw [abs_zero]; have := O.hP_nonneg P; positivity
        · rcases le_or_gt (T.pQ P) A.J with h4 | h4
          · have h8 : mQ T P = T.pQ P := by unfold mQ; omega
            have h9 := O.bQ1 P hP
            have h10 := O.res_num (T.pQ P)
            have h11 : ((A.L : ℝ) ^ A.J) ^ (-X.D.Δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by linarith)) (by linarith)
            refine (hpt P hP).trans (le_trans ?_ (le_add_of_nonneg_right (by have := O.hP_nonneg P; positivity)))
            rw [h8]
            set m := T.pQ P with hm
            calc _ ≤ 288 * n1 X.D.ρ * Ce * (A.L : ℝ) ^ 2 * 4 ^ N * (1 * (X.D.Kρ ^ m * ((A.L : ℝ) ^ m)⁻¹ ^ 2) * (ϱ * (A.L : ℝ) ^ (5 / 3 * (m : ℝ)))) := by gcongr
              _ = 288 * n1 X.D.ρ * Ce * (A.L : ℝ) ^ 2 * 4 ^ N * ϱ * (X.D.Kρ ^ m * ((A.L : ℝ) ^ m)⁻¹ ^ 2 * (A.L : ℝ) ^ (5 / 3 * (m : ℝ))) := by ring
              _ ≤ 288 * n1 X.D.ρ * Ce * (A.L : ℝ) ^ 2 * 4 ^ N * ϱ * 1 := by gcongr
              _ = _ := mul_one _
          · have h8 : mQ T P = A.J := by unfold mQ; omega
            refine (hpt P hP).trans (le_trans ?_ (le_add_of_nonneg_left (by positivity)))
            rw [Cpt.hP, if_pos h3, h8]
            have h12 := O.K_num A.J
            have ht : (0 : ℝ) < (A.L : ℝ) ^ A.J := by positivity
            have ht1 : (1 : ℝ) ≤ (A.L : ℝ) ^ A.J := one_le_pow₀ (by linarith)
            have h13 : ((A.L : ℝ) ^ A.J) ^ (-X.D.Δ) * (X.D.Kρ ^ A.J * ((A.L : ℝ) ^ A.J)⁻¹ ^ 2) ≤ ((A.L : ℝ) ^ A.J) ^ (-(5 / 2) : ℝ) := by
              have e1 : ((A.L : ℝ) ^ A.J) ^ (-X.D.Δ) = ((A.L : ℝ) ^ A.J)⁻¹ * ((A.L : ℝ) ^ A.J) ^ (1 - X.D.Δ) := by
                rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_one]; field_simp
              have e2 : ((A.L : ℝ) ^ (-(3 / 2) : ℝ) / 2) ^ A.J ≤ ((A.L : ℝ) ^ A.J) ^ (-(3 / 2) : ℝ) := by
                rw [← Real.rpow_natCast (A.L : ℝ) A.J, ← Real.rpow_mul hL.le, mul_comm, Real.rpow_mul hL.le, Real.rpow_natCast]
                exact pow_le_pow_left₀ (by positivity) (half_le_self (by positivity)) _
              have e3 : ((A.L : ℝ) ^ A.J) ^ (-(5 / 2) : ℝ) = ((A.L : ℝ) ^ A.J)⁻¹ * ((A.L : ℝ) ^ A.J) ^ (-(3 / 2) : ℝ) := by
                rw [← Real.rpow_neg_one, ← Real.rpow_add ht]; norm_num
              rw [e1, e3, mul_assoc]
              exact mul_le_mul_of_nonneg_left (le_trans h12 e2) (by positivity)
            gcongr
      · rw [RQ_supp hx, abs_zero, if_neg hx, indicator_of_notMem hx]; simp
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h2).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    refine add_le_add ?_ le_rfl
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (cnt_Nb (T := T) x) (by positivity)
  have hG0 := i1 _ fun c => hG_nonneg (X := X) N ϱ c (σ c)
  have hF0 := i1 _ fun c => O.hF_nonneg c (σ c)
  have e : (X.Er S σ : E3 → ℝ) x = ∑ c ∈ Ef S σ, (X.Gc c.1 (σ c).2 : E3 → ℝ) x + ∑ c ∈ Ef S σ, (X.D.it A.L c.1.lev (mc c (σ c)) (X.Fc c.1 (σ c).1) : E3 → ℝ) x +
      ∑ P ∈ T.Cs, (X.D.it A.L (A.J + 1) (mQ T P) (X.FQ P) : E3 → ℝ) x := by
    rw [← sm_sum_apply, ← sm_sum_apply, ← sm_sum_apply]; rfl
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hG1 hF1)) hP1).trans ?_)
  set Z := CZ (n1 X.D.ρ) Ce A.L N with hZ
  have p1 : (0 : ℝ) ≤ (3 * (A.L : ℝ)) ^ 3 * (288 * n1 X.D.ρ * Ce * (A.L : ℝ) ^ 2 * 4 ^ N) := by positivity
  have p2 : (0 : ℝ) ≤ 8 * (A.L : ℝ) ^ 3 * (A.L : ℝ) ^ 2 * (3 * 2 ^ N + 108 * n1 X.D.ρ * 2 ^ N) := by positivity
  have p3 : (0 : ℝ) ≤ 108 * n1 X.D.ρ * 2 ^ N * (A.L : ℝ) ^ 3 := by positivity
  have p4 : (0 : ℝ) ≤ 3 * 2 ^ N := by positivity
  have p5 : (0 : ℝ) ≤ 288 * n1 X.D.ρ * Ce * (A.L : ℝ) ^ 2 * 4 ^ N := by positivity
  have p6 : (0 : ℝ) ≤ 8 * (A.L : ℝ) ^ 3 * (A.L : ℝ) ^ 2 := by positivity
  have z1 : 3 * 2 ^ N ≤ Z := by rw [hZ]; unfold CZ; linarith
  have z2 : 108 * n1 X.D.ρ * 2 ^ N * (A.L : ℝ) ^ 3 ≤ Z := by rw [hZ]; unfold CZ; linarith
  have z3 : 288 * n1 X.D.ρ * Ce * (A.L : ℝ) ^ 2 * 4 ^ N ≤ Z := by rw [hZ]; unfold CZ; linarith
  have z4 : 8 * (A.L : ℝ) ^ 3 * (A.L : ℝ) ^ 2 * (3 * 2 ^ N) + 8 * (A.L : ℝ) ^ 3 * (A.L : ℝ) ^ 2 * (108 * n1 X.D.ρ * 2 ^ N) + (3 * (A.L : ℝ)) ^ 3 * (288 * n1 X.D.ρ * Ce * (A.L : ℝ) ^ 2 * 4 ^ N) ≤ Z := by
    rw [hZ]; unfold CZ; linarith
  have y1 := mul_le_mul_of_nonneg_right z1 hG0
  have y2 := mul_le_mul_of_nonneg_right z2 hF0
  have y3 := mul_le_mul_of_nonneg_right z3 i2
  have y4 := mul_le_mul_of_nonneg_right z4 (by linarith : (0 : ℝ) ≤ ϱ)
  linarith

/-! ### 四次方的积分 -/

/-- 四次方的积分的常数。 -/
noncomputable def C4 (Z L : ℝ) : ℝ := 64 * Z ^ 4 * (16 + (8 * L ^ 9) * L ^ 3 * 128 + (3 * L) ^ 9 * (3 * L) ^ 3)

lemma C4_arith {Z L ϱ v U1 U2 U3 I J1 J2 : ℝ} (hZ : 0 ≤ Z) (hL : 0 ≤ L) (hv : 0 ≤ v) (h1 : 0 ≤ U1) (h2 : 0 ≤ U2) (h3 : 0 ≤ U3) (hϱ : 1 ≤ ϱ)
    (m1 : Z ^ 4 * J1 ≤ Z ^ 4 * (8 * L ^ 9 * L ^ 3 * (128 * (U1 + U2)))) (m2 : Z ^ 4 * J2 ≤ Z ^ 4 * ((3 * L) ^ 9 * (3 * L) ^ 3 * U3)) :
    64 * (I + v * (Z * (2 * ϱ)) ^ 4 + Z ^ 4 * J1 + Z ^ 4 * J2) ≤ 64 * I + C4 Z L * (ϱ ^ 4 * v + U1 + U2 + U3) := by
  have r1 : 0 ≤ (8 * L ^ 9 * L ^ 3 * 128 + (3 * L) ^ 9 * (3 * L) ^ 3) * (ϱ ^ 4 * v) := by positivity
  have r2 : 0 ≤ (16 + (3 * L) ^ 9 * (3 * L) ^ 3) * (U1 + U2) := by positivity
  have r3 : 0 ≤ (16 + 8 * L ^ 9 * L ^ 3 * 128) * U3 := by positivity
  have r4 := mul_nonneg (by positivity : (0 : ℝ) ≤ 64 * Z ^ 4) (add_nonneg (add_nonneg r1 r2) r3)
  calc _ ≤ 64 * (I + v * (Z * (2 * ϱ)) ^ 4 + Z ^ 4 * (8 * L ^ 9 * L ^ 3 * (128 * (U1 + U2))) + Z ^ 4 * ((3 * L) ^ 9 * (3 * L) ^ 3 * U3)) := by linarith
    _ ≤ _ := le_add_of_nonneg_right r4
    _ = _ := by unfold C4; ring

include O in
/-- 胞腔的阶梯函数。 -/
lemma Ok.bump_L4 (E : Finset A.C) (f : A.C → ℝ) : Integrable (fun x : E3 => (∑ c ∈ E, (Sq A.L c.1).indicator (fun _ => f c) x) ^ 4) ∧
    ∫ x : E3, (∑ c ∈ E, (Sq A.L c.1).indicator (fun _ => f c) x) ^ 4 ≤ 8 * (A.L : ℝ) ^ 9 * (A.L : ℝ) ^ 3 * ∑ c ∈ E, (8 * (A.L : ℝ) ^ 3) ^ c.1.lev * f c ^ 4 := by
  have hL := Lpos (A := A)
  have h1 := L4box E (fun c k => (ctr A.L c.1 k : ℝ)) (fun c => Rc A.L c.1.lev + (A.L : ℝ) ^ c.1.lev) (fun c _ => by have := Rc_pos (L := A.L) c.1.lev; positivity)
    f (fun c => (2 : ℝ)⁻¹ ^ c.1.lev) (fun c _ => by positivity) (B := 2 * (A.L : ℝ) ^ 3) fun x => by
      have h2 := O.sum_lev E x (fun c => (Sq A.L c.1).indicator (fun _ => (2 : ℝ)⁻¹ ^ c.1.lev) x) (fun i => (2 : ℝ)⁻¹ ^ i) (fun i => by positivity)
        (fun c _ h => indicator_of_notMem h _) fun c _ h => by rw [indicator_of_mem h, abs_of_nonneg (by positivity)]
      have h3 : ∑ i ∈ Finset.range (A.J + 1), (2 : ℝ)⁻¹ ^ i ≤ 2 := by
        have := sum_le_hasSum (f := fun i : ℕ => (2 : ℝ)⁻¹ ^ i) (Finset.range (A.J + 1)) (fun i _ => (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ i)) (hasSum_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num))
        exact this.trans (by norm_num)
      refine (le_abs_self _).trans (h2.trans ?_)
      nlinarith [pow_pos hL 3]
  refine ⟨h1.1, h1.2.trans ?_⟩
  have e : (2 * (A.L : ℝ) ^ 3) ^ 3 = 8 * (A.L : ℝ) ^ 9 := by ring
  rw [e, mul_assoc (8 * (A.L : ℝ) ^ 9)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  have h2 := O.Sq_r c.1
  have h3 : (2 * A.r + 4 : ℝ) ≤ A.L := by exact_mod_cast A.r_le
  have hu : (0 : ℝ) < (A.L : ℝ) ^ c.1.lev := by positivity
  have h4 : 2 * (Rc A.L c.1.lev + (A.L : ℝ) ^ c.1.lev) ≤ (A.L : ℝ) * (A.L : ℝ) ^ c.1.lev := by nlinarith
  have h5 := pow_le_pow_left₀ (by have := Rc_pos (L := A.L) c.1.lev; positivity) h4 3
  have h6 : 0 ≤ f c ^ 4 := by positivity
  calc _ ≤ ((2 : ℝ)⁻¹ ^ c.1.lev)⁻¹ ^ 3 * f c ^ 4 * ((A.L : ℝ) * (A.L : ℝ) ^ c.1.lev) ^ 3 := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = _ := by
        have e2 : ((2 : ℝ)⁻¹ ^ c.1.lev)⁻¹ ^ 3 = 8 ^ c.1.lev := by rw [← inv_pow, inv_inv, ← pow_mul, mul_comm, pow_mul]; norm_num
        rw [e2, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm c.1.lev 3]; ring

/-- 最粗的场的阶梯函数。 -/
lemma bumpP_L4 (Cs' : Finset Blk) (hC : Cs' ⊆ T.Cs) (f : Blk → ℝ) : Integrable (fun x : E3 => (∑ P ∈ Cs', (Nb A P).indicator (fun _ => f P) x) ^ 4) ∧
    ∫ x : E3, (∑ P ∈ Cs', (Nb A P).indicator (fun _ => f P) x) ^ 4 ≤ (3 * (A.L : ℝ)) ^ 9 * (3 * (A.L : ℝ)) ^ 3 * ∑ P ∈ Cs', ((A.L : ℝ) ^ A.J) ^ 3 * f P ^ 4 := by
  have hL := Lpos (A := A)
  have hL1 := L180 (A := A)
  have ht : (0 : ℝ) < (A.L : ℝ) ^ A.J := by positivity
  have h1 := L4box Cs' (fun P k => (ctr A.L P k : ℝ)) (fun _ => (A.L : ℝ) ^ A.J + (A.L : ℝ) ^ (A.J + 1)) (fun _ _ => by positivity)
    f (fun _ => 1) (fun _ _ => one_pos) (B := (3 * (A.L : ℝ)) ^ 3) fun x => by
      refine le_trans ?_ (cnt_Nb (T := T) x)
      have e : ∀ P, {x : E3 | ∀ k, |x k - (ctr A.L P k : ℝ)| ≤ (A.L : ℝ) ^ A.J + (A.L : ℝ) ^ (A.J + 1)}.indicator (fun _ => (1 : ℝ)) x = if x ∈ Nb A P then 1 else 0 := fun P => by
        by_cases h : x ∈ Nb A P
        · rw [if_pos h]; exact indicator_of_mem h _
        · rw [if_neg h]; exact indicator_of_notMem h _
      simp only [e]
      rw [Finset.sum_boole]
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hC)
  refine ⟨h1.1, h1.2.trans ?_⟩
  have e : ((3 * (A.L : ℝ)) ^ 3) ^ 3 = (3 * (A.L : ℝ)) ^ 9 := by ring
  rw [e, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun P _ => ?_
  have h4 : 2 * ((A.L : ℝ) ^ A.J + (A.L : ℝ) ^ (A.J + 1)) ≤ 3 * A.L * (A.L : ℝ) ^ A.J := by rw [pow_succ]; nlinarith
  have h5 := pow_le_pow_left₀ (by positivity) h4 3
  calc _ ≤ (1 : ℝ)⁻¹ ^ 3 * f P ^ 4 * (3 * A.L * (A.L : ℝ) ^ A.J) ^ 3 := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = _ := by ring

/-- 碰到 `Y` 的胞腔。 -/
noncomputable def near (S : Strat A.C) (σ : A.C → Yc) (Y : Set E3) : Finset A.C := (Ef S σ).filter fun c => (Sq A.L c.1 ∩ Y).Nonempty

/-- 碰到 `Y` 的 `L^J`-块。 -/
noncomputable def nearP (T : A.Sta) (Y : Set E3) : Finset Blk := T.Cs.filter fun P => (Nb A P ∩ Y).Nonempty

lemma bump_near {Y : Set E3} (f : A.C → ℝ) {x : E3} (hx : x ∈ Y) : bump S σ f x = ∑ c ∈ near S σ Y, (Sq A.L c.1).indicator (fun _ => f c) x := by
  rw [bump, near, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs with h
  · rfl
  · exact indicator_of_notMem (fun h1 => h ⟨x, h1, hx⟩) _

lemma bumpP_near {Y : Set E3} (f : Blk → ℝ) {x : E3} (hx : x ∈ Y) : bumpP T f x = ∑ P ∈ nearP T Y, (Nb A P).indicator (fun _ => f P) x := by
  rw [bumpP, nearP, Finset.sum_filter]
  refine Finset.sum_congr rfl fun P _ => ?_
  split_ifs with h
  · rfl
  · exact indicator_of_notMem (fun h1 => h ⟨x, h1, hx⟩) _

include O in
/-- `hG` 的四次方：`(ω^G)⁶ 1_{ω^G > ϱ}`。 -/
lemma Ok.hG_four (hΔ2 : 7 / 10 ≤ X.D.Δ) (c : A.C) (y : Yc) : (8 * (A.L : ℝ) ^ 3) ^ c.1.lev * X.hG N ϱ c y ^ 4 ≤
    if ϱ < X.D.om A.L (N + 2) c.1 y.2 then X.D.om A.L (N + 2) c.1 y.2 ^ 6 else 0 := by
  have hL := Lpos (A := A)
  have hL1 := L180 (A := A)
  have hϱ := O.ϱ1
  set W := X.D.om A.L (N + 2) c.1 y.2 with hW
  set i := c.1.lev with hi
  have h0 : (1 : ℝ) ≤ (A.L : ℝ) ^ (1 / 2 * (i : ℝ)) := Real.one_le_rpow (by linarith) (by positivity)
  unfold hG
  by_cases h : ϱ * (A.L : ℝ) ^ (1 / 2 * (i : ℝ)) < W
  · rw [if_pos h]
    have h1 : ϱ < W := lt_of_le_of_lt (le_mul_of_one_le_right (by linarith) h0) h
    rw [if_pos h1]
    have hW1 : 1 ≤ W := by linarith
    have h2 : (A.L : ℝ) ^ (1 / 2 * (i : ℝ)) ≤ W := by nlinarith
    -- `8 L^{3-4Δ} ≤ L`
    have h3 : (8 : ℝ) ≤ (A.L : ℝ) ^ (4 / 5 : ℝ) := by
      have h4 : ((32 : ℝ)) ^ (4 / 5 : ℝ) = 16 := by
        rw [show (32 : ℝ) = 2 ^ (5 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      have h5 := Real.rpow_le_rpow (by norm_num) (by linarith : (32 : ℝ) ≤ A.L) (by norm_num : (0 : ℝ) ≤ 4 / 5)
      linarith
    have h6 : 8 * (A.L : ℝ) ^ 3 * ((A.L : ℝ) ^ (-X.D.Δ)) ^ 4 ≤ A.L := by
      rw [← Real.rpow_natCast (_ ^ (-X.D.Δ)) 4, ← Real.rpow_mul hL.le, ← Real.rpow_natCast (A.L : ℝ) 3]
      calc _ ≤ (A.L : ℝ) ^ (4 / 5 : ℝ) * (A.L : ℝ) ^ ((3 : ℕ) : ℝ) * (A.L : ℝ) ^ (-X.D.Δ * ((4 : ℕ) : ℝ)) := by gcongr
        _ = (A.L : ℝ) ^ (4 / 5 + ((3 : ℕ) : ℝ) + -X.D.Δ * ((4 : ℕ) : ℝ)) := by rw [Real.rpow_add hL, Real.rpow_add hL]
        _ ≤ (A.L : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
        _ = A.L := Real.rpow_one _
    have h7 : (A.L : ℝ) ^ i ≤ W ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h2 2
      rw [← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul hL.le, show 1 / 2 * (i : ℝ) * ((2 : ℕ) : ℝ) = i by push_cast; ring, Real.rpow_natCast] at this
      exact this
    have e : uu A.L c.1 ^ (-X.D.Δ) = ((A.L : ℝ) ^ (-X.D.Δ)) ^ i := by
      show ((A.L : ℝ) ^ i) ^ (-X.D.Δ) = _
      rw [← Real.rpow_natCast (A.L : ℝ) i, ← Real.rpow_mul hL.le, mul_comm, Real.rpow_mul hL.le, Real.rpow_natCast]
    rw [e]
    calc _ = (8 * (A.L : ℝ) ^ 3 * ((A.L : ℝ) ^ (-X.D.Δ)) ^ 4) ^ i * W ^ 4 := by
          rw [mul_pow (8 * (A.L : ℝ) ^ 3) (_ ^ 4), mul_pow _ W, ← pow_mul _ i 4, ← pow_mul _ 4 i, mul_comm i 4, mul_assoc]
      _ ≤ (A.L : ℝ) ^ i * W ^ 4 := by gcongr
      _ ≤ W ^ 2 * W ^ 4 := by gcongr
      _ = _ := by ring
  · rw [if_neg h, zero_pow (by norm_num), mul_zero]; split_ifs <;> positivity

include O in
/-- `hF` 的四次方，(15.15)。 -/
lemma Ok.hF_four (c : A.C) (y : Yc) : (8 * (A.L : ℝ) ^ 3) ^ c.1.lev * X.hF N w c y ^ 4 ≤
    if X.Rg c.1 then w⁻¹ ^ 4 * ((A.L : ℝ) ^ (3 * c.1.lev))⁻¹ * X.D.om A.L (N + 2) c.1 y.1 ^ 4 else 0 := by
  have hL := Lpos (A := A)
  have hw := O.w0
  unfold hF
  split_ifs
  · have h1 : 8 * (A.L : ℝ) ^ 3 * ((A.L : ℝ) ^ (-(3 / 2) : ℝ) / 2) ^ 4 = ((A.L : ℝ) ^ 3)⁻¹ / 2 := by
      rw [div_pow, ← Real.rpow_natCast (_ ^ _) 4, ← Real.rpow_mul hL.le]
      have : (A.L : ℝ) ^ (-(3 / 2) * ((4 : ℕ) : ℝ)) = ((A.L : ℝ) ^ 6)⁻¹ := by
        rw [show -(3 / 2 : ℝ) * ((4 : ℕ) : ℝ) = -((6 : ℕ) : ℝ) by push_cast; norm_num, Real.rpow_neg hL.le, Real.rpow_natCast]
      rw [this]; field_simp; norm_num
    calc _ = w⁻¹ ^ 4 * (8 * (A.L : ℝ) ^ 3 * ((A.L : ℝ) ^ (-(3 / 2) : ℝ) / 2) ^ 4) ^ c.1.lev * X.D.om A.L (N + 2) c.1 y.1 ^ 4 := by
          rw [mul_pow (8 * (A.L : ℝ) ^ 3), mul_pow _ (X.D.om A.L (N + 2) c.1 y.1), mul_pow w⁻¹, ← pow_mul (_ / 2), ← pow_mul (_ / 2), mul_comm c.1.lev 4]; ring
      _ ≤ w⁻¹ ^ 4 * (((A.L : ℝ) ^ 3)⁻¹) ^ c.1.lev * X.D.om A.L (N + 2) c.1 y.1 ^ 4 := by
          rw [h1]
          have : (((A.L : ℝ) ^ 3)⁻¹ / 2) ^ c.1.lev ≤ (((A.L : ℝ) ^ 3)⁻¹) ^ c.1.lev := pow_le_pow_left₀ (by positivity) (half_le_self (by positivity)) _
          gcongr
      _ = _ := by rw [inv_pow (A.L ^ 3 : ℝ), ← pow_mul]
  · rw [zero_pow (by norm_num), mul_zero]

include O in
/-- `hP` 的四次方。 -/
lemma Ok.hP_four (P : Blk) : ((A.L : ℝ) ^ A.J) ^ 3 * X.hP bQ P ^ 4 ≤ if X.FQ P ≠ 0 then (((A.L : ℝ) ^ A.J) ^ 7)⁻¹ * bQ P ^ 4 else 0 := by
  have hL := Lpos (A := A)
  have ht : (0 : ℝ) < (A.L : ℝ) ^ A.J := by positivity
  unfold Cpt.hP
  split_ifs
  · refine le_of_eq ?_
    rw [mul_pow, ← Real.rpow_natCast (_ ^ _) 4, ← Real.rpow_mul ht.le]
    have : ((A.L : ℝ) ^ A.J) ^ (-(5 / 2) * ((4 : ℕ) : ℝ)) = (((A.L : ℝ) ^ A.J) ^ 10)⁻¹ := by
      rw [show -(5 / 2 : ℝ) * ((4 : ℕ) : ℝ) = -((10 : ℕ) : ℝ) by push_cast; norm_num, Real.rpow_neg ht.le, Real.rpow_natCast]
    rw [this]; field_simp
  · rw [zero_pow (by norm_num), mul_zero]

include O in
/-- **竞争者的场的四次方的积分。** -/
theorem Ok.zero_L4 {Y : Set E3} (hY : MeasurableSet Y) (hYv : volume Y ≠ ⊤) (hI : IntegrableOn (fun x : E3 => ((X.a : E3 → ℝ) x * (X.Phi S σ : E3 → ℝ) x) ^ 4) Y)
    (hI' : IntegrableOn (fun x : E3 => (X.Phi' S σ : E3 → ℝ) x ^ 4) Y) :
    ∫ x in Y, (X.Phi' S σ : E3 → ℝ) x ^ 4 ≤ 64 * (∫ x in Y, ((X.a : E3 → ℝ) x * (X.Phi S σ : E3 → ℝ) x) ^ 4) +
      C4 (CZ (n1 X.D.ρ) Ce A.L N) A.L * (ϱ ^ 4 * (volume Y).toReal +
        ∑ c ∈ near S σ Y, (if X.Rg c.1 then w⁻¹ ^ 4 * ((A.L : ℝ) ^ (3 * c.1.lev))⁻¹ * X.D.om A.L (N + 2) c.1 (σ c).1 ^ 4 else 0) +
        ∑ c ∈ near S σ Y, (if ϱ < X.D.om A.L (N + 2) c.1 (σ c).2 then X.D.om A.L (N + 2) c.1 (σ c).2 ^ 6 else 0) +
        ∑ P ∈ nearP T Y, (if X.FQ P ≠ 0 then (((A.L : ℝ) ^ A.J) ^ 7)⁻¹ * bQ P ^ 4 else 0)) := by
  have hL := Lpos (A := A)
  have hL1 := L180 (A := A)
  have hϱ := O.ϱ1
  have hn := X.D.n1ρ_ge
  have hC := O.Ce1
  set Z := CZ (n1 X.D.ρ) Ce A.L N with hZ
  have hZ1 : 1 ≤ Z := by
    have p1 : (0 : ℝ) ≤ (3 * (A.L : ℝ)) ^ 3 * (288 * n1 X.D.ρ * Ce * (A.L : ℝ) ^ 2 * 4 ^ N) := by positivity
    have p2 : (0 : ℝ) ≤ 8 * (A.L : ℝ) ^ 3 * (A.L : ℝ) ^ 2 * (3 * 2 ^ N + 108 * n1 X.D.ρ * 2 ^ N) := by positivity
    have p3 : (0 : ℝ) ≤ 108 * n1 X.D.ρ * 2 ^ N * (A.L : ℝ) ^ 3 := by positivity
    have p4 : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
    have p5 : (0 : ℝ) ≤ 288 * n1 X.D.ρ * Ce * (A.L : ℝ) ^ 2 * 4 ^ N := by positivity
    have p6 : (0 : ℝ) ≤ 8 * (A.L : ℝ) ^ 3 * (A.L : ℝ) ^ 2 := by positivity
    rw [hZ]; unfold CZ; linarith
  set f : A.C → ℝ := fun c => X.hG N ϱ c (σ c) + X.hF N w c (σ c) with hf
  set F1 : E3 → ℝ := fun x => ∑ c ∈ near S σ Y, (Sq A.L c.1).indicator (fun _ => 2 * X.hG N ϱ c (σ c) + X.hF N w c (σ c)) x with hF1
  set F2 : E3 → ℝ := fun x => ∑ P ∈ nearP T Y, (Nb A P).indicator (fun _ => X.hP bQ P) x with hF2
  have hpt : ∀ x ∈ Y, |(X.Phi' S σ : E3 → ℝ) x| ≤ |(X.a : E3 → ℝ) x * (X.Phi S σ : E3 → ℝ) x| + Z * (2 * ϱ) + Z * F1 x + Z * F2 x := by
    intro x hx
    have h1 := O.PhiG_zero (S := S) (σ := σ) x
    have h2 := O.Er_zero (S := S) (σ := σ) x
    rw [← hZ] at h1 h2
    have hb := O.b_le x
    have h3 : |(X.b : E3 → ℝ) x * (X.PhiG S σ : E3 → ℝ) x| ≤ Z * ϱ + bump S σ (fun c => X.hG N ϱ c (σ c)) x := by
      rw [abs_mul]
      calc _ ≤ 1 * |(X.PhiG S σ : E3 → ℝ) x| := mul_le_mul_of_nonneg_right hb (abs_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact h1
    have h4 : bump S σ (fun c => X.hG N ϱ c (σ c)) x + Z * bump S σ (fun c => X.hG N ϱ c (σ c)) x + Z * bump S σ (fun c => X.hF N w c (σ c)) x ≤ Z * F1 x := by
      have e1 : F1 x = 2 * bump S σ (fun c => X.hG N ϱ c (σ c)) x + bump S σ (fun c => X.hF N w c (σ c)) x := by
        rw [bump_near _ hx, bump_near _ hx, hF1, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases h : x ∈ Sq A.L c.1
        · simp only [indicator_of_mem h]
        · simp only [indicator_of_notMem h]; ring
      have h5 : 0 ≤ bump S σ (fun c => X.hG N ϱ c (σ c)) x := Finset.sum_nonneg fun c _ => indicator_nonneg (fun _ _ => hG_nonneg N ϱ c _) x
      rw [e1]; nlinarith
    have h6 : F2 x = bumpP T (X.hP bQ) x := (bumpP_near _ hx).symm
    have e : (X.Phi' S σ : E3 → ℝ) x = (X.a : E3 → ℝ) x * (X.Phi S σ : E3 → ℝ) x + (X.b : E3 → ℝ) x * (X.PhiG S σ : E3 → ℝ) x + (X.Er S σ : E3 → ℝ) x := rfl
    rw [e, h6]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith
  have hp4 : ∀ x ∈ Y, (X.Phi' S σ : E3 → ℝ) x ^ 4 ≤ 64 * (((X.a : E3 → ℝ) x * (X.Phi S σ : E3 → ℝ) x) ^ 4 + (Z * (2 * ϱ)) ^ 4 + Z ^ 4 * F1 x ^ 4 + Z ^ 4 * F2 x ^ 4) := by
    intro x hx
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hpt x hx) 4
    have h2 := h1.trans (four4 _ _ _ _)
    have e : ∀ r : ℝ, |r| ^ 4 = r ^ 4 := fun r => by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]
    rw [e, e, mul_pow Z (F1 x), mul_pow Z (F2 x)] at h2
    exact h2
  obtain ⟨i1, j1⟩ := O.bump_L4 (near S σ Y) fun c => 2 * X.hG N ϱ c (σ c) + X.hF N w c (σ c)
  obtain ⟨i2, j2⟩ := bumpP_L4 (T := T) (nearP T Y) (Finset.filter_subset _ _) (X.hP bQ)
  have hR : IntegrableOn (fun x : E3 => 64 * (((X.a : E3 → ℝ) x * (X.Phi S σ : E3 → ℝ) x) ^ 4 + (Z * (2 * ϱ)) ^ 4 + Z ^ 4 * F1 x ^ 4 + Z ^ 4 * F2 x ^ 4)) Y :=
    (((hI.add (integrableOn_const hYv)).add (i1.integrableOn.const_mul _)).add (i2.integrableOn.const_mul _)).const_mul _
  refine (setIntegral_mono_on hI' hR hY hp4).trans ?_
  have c1 : IntegrableOn (fun _ : E3 => (Z * (2 * ϱ)) ^ 4) Y := integrableOn_const hYv
  have e1 := int4 hYv hI (i1.integrableOn (s := Y)) (i2.integrableOn (s := Y)) ((Z * (2 * ϱ)) ^ 4) (Z ^ 4)
  refine (le_of_eq e1).trans ?_
  have k1 : ∫ x in Y, F1 x ^ 4 ≤ ∫ x, F1 x ^ 4 := setIntegral_le_integral i1 (ae_of_all _ fun x => by positivity)
  have k2 : ∫ x in Y, F2 x ^ 4 ≤ ∫ x, F2 x ^ 4 := setIntegral_le_integral i2 (ae_of_all _ fun x => by positivity)
  -- 胞腔的四次和
  have k3 : ∑ c ∈ near S σ Y, (8 * (A.L : ℝ) ^ 3) ^ c.1.lev * (2 * X.hG N ϱ c (σ c) + X.hF N w c (σ c)) ^ 4 ≤
      128 * (∑ c ∈ near S σ Y, (if X.Rg c.1 then w⁻¹ ^ 4 * ((A.L : ℝ) ^ (3 * c.1.lev))⁻¹ * X.D.om A.L (N + 2) c.1 (σ c).1 ^ 4 else 0) +
        ∑ c ∈ near S σ Y, (if ϱ < X.D.om A.L (N + 2) c.1 (σ c).2 then X.D.om A.L (N + 2) c.1 (σ c).2 ^ 6 else 0)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    have h1 := O.hG_four O.Δ1 c (σ c)
    have h2 := O.hF_four c (σ c)
    have h3 : (2 * X.hG N ϱ c (σ c) + X.hF N w c (σ c)) ^ 4 ≤ 8 * ((2 * X.hG N ϱ c (σ c)) ^ 4 + X.hF N w c (σ c) ^ 4) := by
      have := four4 (2 * X.hG N ϱ c (σ c)) (X.hF N w c (σ c)) 0 0
      nlinarith [sq_nonneg (2 * X.hG N ϱ c (σ c) - X.hF N w c (σ c)), sq_nonneg ((2 * X.hG N ϱ c (σ c)) ^ 2 - X.hF N w c (σ c) ^ 2),
        sq_nonneg ((2 * X.hG N ϱ c (σ c) - X.hF N w c (σ c)) ^ 2), mul_nonneg (sq_nonneg (2 * X.hG N ϱ c (σ c) - X.hF N w c (σ c))) (sq_nonneg (2 * X.hG N ϱ c (σ c) + X.hF N w c (σ c)))]
    have h4 : (0 : ℝ) ≤ (8 * (A.L : ℝ) ^ 3) ^ c.1.lev := by positivity
    have h5 := mul_le_mul_of_nonneg_left h3 h4
    have h6 : 0 ≤ (8 * (A.L : ℝ) ^ 3) ^ c.1.lev * X.hF N w c (σ c) ^ 4 := by have := O.hF_nonneg c (σ c); positivity
    nlinarith
  have k4 : ∑ P ∈ nearP T Y, ((A.L : ℝ) ^ A.J) ^ 3 * X.hP bQ P ^ 4 ≤ ∑ P ∈ nearP T Y, (if X.FQ P ≠ 0 then (((A.L : ℝ) ^ A.J) ^ 7)⁻¹ * bQ P ^ 4 else 0) :=
    Finset.sum_le_sum fun P _ => O.hP_four P
  set U1 := ∑ c ∈ near S σ Y, (if X.Rg c.1 then w⁻¹ ^ 4 * ((A.L : ℝ) ^ (3 * c.1.lev))⁻¹ * X.D.om A.L (N + 2) c.1 (σ c).1 ^ 4 else 0) with hU1
  set U2 := ∑ c ∈ near S σ Y, (if ϱ < X.D.om A.L (N + 2) c.1 (σ c).2 then X.D.om A.L (N + 2) c.1 (σ c).2 ^ 6 else 0) with hU2
  set U3 := ∑ P ∈ nearP T Y, (if X.FQ P ≠ 0 then (((A.L : ℝ) ^ A.J) ^ 7)⁻¹ * bQ P ^ 4 else 0) with hU3
  have s1 : 0 ≤ U1 := Finset.sum_nonneg fun c _ => by have := O.w0; split_ifs <;> positivity
  have s2 : 0 ≤ U2 := Finset.sum_nonneg fun c _ => by split_ifs <;> positivity
  have s3 : 0 ≤ U3 := Finset.sum_nonneg fun P _ => by split_ifs <;> positivity
  have l1 := k1.trans (j1.trans (mul_le_mul_of_nonneg_left k3 (by positivity)))
  have l2 := k2.trans (j2.trans (mul_le_mul_of_nonneg_left k4 (by positivity)))
  have hZ4 : 0 < Z ^ 4 := by positivity
  have m1 := mul_le_mul_of_nonneg_left l1 hZ4.le
  have m2 := mul_le_mul_of_nonneg_left l2 hZ4.le
  have hv : 0 ≤ (volume Y).toReal := ENNReal.toReal_nonneg
  exact C4_arith (by positivity) (by positivity) hv s1 s2 s3 hϱ m1 m2

end

end Cpt

end FC

end Flow

end ConformalPhi4
