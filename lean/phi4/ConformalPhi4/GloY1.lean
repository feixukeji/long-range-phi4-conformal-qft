/-
自举的一步，II：较低的水平的场的指数尾。
-/
import ConformalPhi4.GloX

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

namespace Md

open Classical in
section

variable {m : Md} {v : VB m.s} {J J' : ℕ} {η : ℝ} {mw : ℕ} {r r' : ℤ} {Λ : ℝ} {h : HΔ m.s} {d : ℝ} {k q : ℕ}

variable (m) in
/-- 附近的胞腔的个数的界。 -/
noncomputable def nb (J : ℕ) : ℝ := J * (2 * (m.s.L : ℝ) + 1) ^ 3

lemma nb_nonneg : 0 ≤ nb m J := by have := m.s.L0; unfold nb; positivity

variable (m J J') in
/-- 场与附近的噪声超过 `T` 的事件。 -/
noncomputable def evo (z : Pos) (T : ℝ) : Option m.C → Set m.Om
  | none => {u | T < bn m.s.D.Δ (m.s.N + 2) ((m.s.L : ℝ) ^ J') (fun i => (z i : ℝ)) (m.bJ J u)}
  | some c => {u | T < m.s.D.om m.s.L (m.s.N + 5) c.1 (u.1 c).1}

/-- 包含关系。 -/
lemma evo_sub (hJ' : J' ≤ J) (z : Pos) {T T₁ : ℝ} (hT10 : 0 ≤ T₁) (hT : T₁ + √(c0 m.s) * (nb m J * T₁) ≤ T) :
    {u | T < bn m.s.D.Δ (m.s.N + 2) ((m.s.L : ℝ) ^ J') (fun i => (z i : ℝ)) (m.bJ J' u)} ⊆ ⋃ o ∈ insert none ((m.NB J J' z).image some), evo m J J' z T₁ o := fun u hu => by
  have hu' : T < bn m.s.D.Δ (m.s.N + 2) ((m.s.L : ℝ) ^ J') (fun i => (z i : ℝ)) (m.bJ J' u) := hu
  by_contra hcon
  simp only [Set.mem_iUnion, not_exists] at hcon
  have h1 : bn m.s.D.Δ (m.s.N + 2) ((m.s.L : ℝ) ^ J') (fun i => (z i : ℝ)) (m.bJ J u) ≤ T₁ := not_lt.1 (hcon none (Finset.mem_insert_self _ _))
  have h2 : ∀ c ∈ m.NB J J' z, m.s.D.om m.s.L (m.s.N + 5) c.1 (u.1 c).1 ≤ T₁ := fun c hc => not_lt.1 (hcon (some c) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hc)))
  have h3 := bJ_low hJ' z u
  have h4 : ∑ c ∈ m.NB J J' z, m.s.D.om m.s.L (m.s.N + 5) c.1 (u.1 c).1 ≤ nb m J * T₁ :=
    (Finset.sum_le_card_nsmul _ _ _ h2).trans (by rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (NB_card z) hT10)
  have h5 := mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg (c0 m.s))
  linarith

/-- **较低的水平的最粗的场的指数尾。** -/
theorem tail_low (T0 : m.Tls J ∅ (m.WW₀ v) (ww m J mw) η r (Real.exp (-Λ)) (Real.exp (-Λ))) (C : Cnd m v J ∅ η mw h d r r' k q) (hRg : (r : ℝ) + 2 * (m.s.L : ℝ) ^ J < m.Rg)
    (hJ' : J' ≤ J) {z : Pos} {r'' : ℤ} (hz : ∀ i, |z i| ≤ r'') (hr'' : r'' + (m.s.L : ℤ) ^ (J + 1) + mar m J mw k d ≤ r') {T : ℝ} (hT : 0 ≤ T)
    (hB : 4 * Ks v mw h * Bst v J d k q ≤ (T / (1 + √(c0 m.s) * nb m J)) ^ 2) :
    pA v {u | T < bn m.s.D.Δ (m.s.N + 2) ((m.s.L : ℝ) ^ J') (fun i => (z i : ℝ)) (m.bJ J' u)} ≤ (nb m J + 1) * Ee v mw h Λ (T / (1 + √(c0 m.s) * nb m J)) := by
  have hL1 := m.s.L1; have hL0 := m.s.L0
  have hn := nb_nonneg (m := m) (J := J)
  have hs := Real.sqrt_nonneg (c0 m.s)
  set D := 1 + √(c0 m.s) * nb m J with hD
  have hD1 : 1 ≤ D := by have := mul_nonneg hs hn; linarith
  set T₁ := T / D with hT1
  have hT10 : 0 ≤ T₁ := by positivity
  set E := Ee v mw h Λ T₁ with hE
  have hE0 : 0 ≤ E := (Ee_pos h).le
  have ht : 0 < (m.s.L : ℝ) ^ J' := by positivity
  have hle : (m.s.L : ℝ) ^ J' ≤ (m.s.L : ℝ) ^ J := pow_le_pow_right₀ hL1.le hJ'
  have hmar := mar_nonneg (m := m) (J := J) (mw := mw) (k := k) C.d0
  have hLJ : (0 : ℤ) ≤ (m.s.L : ℤ) ^ (J + 1) := by positivity
  have h6 : T₁ + √(c0 m.s) * (nb m J * T₁) ≤ T := le_of_eq (by rw [hT1, hD]; field_simp)
  refine (pA_mono v (evo_sub hJ' z hT10 h6)).trans ((pA_union v _ _).trans ?_)
  have h1 : ∀ o ∈ insert none ((m.NB J J' z).image some), pA v (evo m J J' z T₁ o) ≤ E := fun o ho => by
    rcases Finset.mem_insert.1 ho with rfl | ho
    · exact tail_b T0 C hRg ht hle (z := fun i => (z i : ℝ)) (r'' := r'') (fun i => by exact_mod_cast hz i) (by linarith) hT10 hB
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ho
      obtain ⟨⟨a1, a2⟩, a3⟩ := (Finset.mem_filter.1 hc).2
      refine tail_om T0 C hRg c a2 (fun i => ?_) hT10 hB
      have b1 := a3 i; have b2 := hz i
      have b3 : (m.s.L : ℤ) ^ (c.1.lev + 1) ≤ (m.s.L : ℤ) ^ (J + 1) := pow_le_pow_right₀ (by have := m.s.large; omega) (by omega)
      have b4 := abs_sub_abs_le_abs_sub (ctr m.s.L c.1 i) (z i)
      have b5 : (r1 (m.lo J ∅) + k * Dw (m.lo J ∅) mw : ℕ) ≤ mar m J mw k d := by
        have e : r1 (m.lo J ∅) + k * Dw (m.lo J ∅) mw = 2 * m.s.L ^ (J + 1) + k * ((140 + Cn m.s * mw) * m.s.L ^ (J + 1)) := rfl
        rw [e]; unfold mar
        have : 0 ≤ ⌈d⌉ := Int.ceil_nonneg C.d0
        have : (0 : ℤ) ≤ 5 * (m.s.L : ℤ) ^ J := by positivity
        linarith
      linarith
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hE0
  have h2 : (insert none ((m.NB J J' z).image some)).card ≤ (m.NB J J' z).card + 1 := (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _)
  calc ((insert none ((m.NB J J' z).image some)).card : ℝ) ≤ ((m.NB J J' z).card + 1 : ℕ) := by exact_mod_cast h2
    _ ≤ _ := by push_cast; linarith [NB_card (m := m) (J := J) (J' := J') z, show nb m J = J * (2 * (m.s.L : ℝ) + 1) ^ 3 from rfl]

end

end Md

end FC

end Flow

end ConformalPhi4
