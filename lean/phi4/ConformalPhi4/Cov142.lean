/-
引理 14.1 给出引理 14.2(b) 的前提 `StepHyp` 中关于协方差的各条。
`b = false`：`u` 的流，`(C, C)`；`b = true`：第 `k` 步，`(C_k, C_{k+1})`，`s = L^{-k}`，`δ = s² = L^{-2k}`。
-/
import ConformalPhi4.Cov141
import ConformalPhi4.PairHyp

open MeasureTheory Set

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Cov141

/-- 两组协方差。 -/
noncomputable def covs (p : ℝ) (u w : E3 → ℝ) (L s : ℝ) : Bool → Cov
  | false => ⟨PU p u 0 1, PU p u 0 1⟩
  | true => ⟨Ck volume p u w s, Ck volume p u w (s / L)⟩

/-- `StepHyp` 中关于 `C`、`C⁺` 的各条。 -/
structure CovHyp (D : Bool → Cov) (L : ℕ) (p B δ : ℝ) : Prop where
  Cm : ∀ b, Measurable (D b).C
  Cpm : ∀ b, Measurable (D b).Cp
  C_le : ∀ b x, |(D b).C x| ≤ B
  C_sub : ∀ b x, |(D b).C 0 - (D b).C x| ≤ B * ‖x‖ ^ 2
  Cp_le : ∀ b x, |(D b).Cp x| ≤ B
  Cp_sub : ∀ b x, |(D b).Cp 0 - (D b).Cp x| ≤ B * ‖x‖ ^ 2
  supp : ∀ b x, 1 ≤ ‖x‖ → (L : ℝ) ^ p * (D b).C ((L : ℝ) • x) = (D b).Cp x
  nC : ∀ x, |(D true).C x - (D false).C x| ≤ B * δ
  nCs : ∀ x, |((D true).C 0 - (D true).C x) - ((D false).C 0 - (D false).C x)| ≤ B * δ * ‖x‖ ^ 2
  nCp : ∀ x, |(D true).Cp x - (D false).Cp x| ≤ B * δ
  nCps : ∀ x, |((D true).Cp 0 - (D true).Cp x) - ((D false).Cp 0 - (D false).Cp x)| ≤ B * δ * ‖x‖ ^ 2

/-- **引理 14.1 ⟹ 协方差的前提**，`B = K (1 + W)`，与 `k`、`L` 无关。 -/
theorem covHyp {u w : E3 → ℝ} {K W p s : ℝ} {L : ℕ} (hu : UOk u K) (hw : WOk volume w W) (hp : 1 ≤ p)
    (hL : 1 ≤ L) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    CovHyp (covs p u w L s) L p (K * (1 + W)) (s ^ 2) := by
  have hK := hu.K0
  have hW := hw.W0
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hKW : 0 ≤ K * W := mul_nonneg hK hW
  have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs0 hs1
  have hsL : (s / L) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) (div_le_self hs0 hL') 2
  have hsL0 : 0 ≤ (s / L) ^ 2 := by positivity
  have a1 : ∀ x, |PU p u 0 1 x| ≤ K * (1 + W) := fun x => (C_bd hu hp x).trans (by nlinarith)
  have a2 : ∀ x, |PU p u 0 1 0 - PU p u 0 1 x| ≤ K * (1 + W) * ‖x‖ ^ 2 := fun x =>
    (C_sub_bd hu hp x).trans (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))
  have a3 : ∀ r x, |Ck volume p u w r x| ≤ K * (1 + W) := fun r x =>
    (lemma_14_1_c0 hu hw hp r x).trans (by nlinarith)
  have a4 : ∀ r, r ^ 2 ≤ 1 → ∀ x, |Ck volume p u w r 0 - Ck volume p u w r x| ≤ K * (1 + W) * ‖x‖ ^ 2 :=
    fun r hr x => (lemma_14_1_c2 hu hw hp r x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by nlinarith) hK) (by positivity))
  have a5 : ∀ r, r ^ 2 ≤ s ^ 2 → ∀ x, |Ck volume p u w r x - PU p u 0 1 x| ≤ K * (1 + W) * s ^ 2 := fun r hr x =>
    (lemma_14_1_d0 hu hw hp r x).trans (by
      have : 0 ≤ s ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hr hKW])
  have a6 : ∀ r, r ^ 2 ≤ s ^ 2 → ∀ x, |(Ck volume p u w r 0 - Ck volume p u w r x) - (PU p u 0 1 0 - PU p u 0 1 x)| ≤
      K * (1 + W) * s ^ 2 * ‖x‖ ^ 2 := fun r hr x =>
    (lemma_14_1_d2 hu hw hp r x).trans (mul_le_mul_of_nonneg_right (by
      have : 0 ≤ s ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hr hKW]) (by positivity))
  have m0 : Measurable (PU p u 0 1) := (PU_cont hp hu.cont 0 1).measurable
  have m1 : ∀ r, Measurable (Ck volume p u w r) := fun r => (sm_cont hw (PU_cont hp hu.cont 0 1) r).measurable
  exact
    { Cm := fun b => by cases b <;> [exact m0; exact m1 _]
      Cpm := fun b => by cases b <;> [exact m0; exact m1 _]
      C_le := fun b x => by cases b <;> [exact a1 x; exact a3 _ x]
      C_sub := fun b x => by cases b <;> [exact a2 x; exact a4 _ hs2 x]
      Cp_le := fun b x => by cases b <;> [exact a1 x; exact a3 _ x]
      Cp_sub := fun b x => by cases b <;> [exact a2 x; exact a4 _ (hsL.trans hs2) x]
      supp := fun b x hx => by cases b <;> [exact C_range hu hp hL' hx; exact Ck_range hu hw hp hL' hs0 hs1 hx]
      nC := a5 s le_rfl
      nCs := a6 s le_rfl
      nCp := a5 _ hsL
      nCps := a6 _ hsL }

end Flow

end ConformalPhi4
