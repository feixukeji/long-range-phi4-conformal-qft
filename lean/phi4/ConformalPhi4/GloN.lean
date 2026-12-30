/-
推论 15.13：最粗的场的二阶矩的递推，`S(r - mar) ≤ ½ S(r) + E₀`。
-/
import ConformalPhi4.GloM

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

/-- Sobolev 不等式的常数，乘上体积与字的个数。 -/
noncomputable def c0 (s : SD) : ℝ := 64 * (bn_sob s.D (s.N + 2)).choose * (wds (s.N + 5)).card

lemma c0_pos (s : SD) : 0 < c0 s := by
  have h := (bn_sob s.D (s.N + 2)).choose_spec.1
  have hw : 0 < ((wds (s.N + 5)).card : ℝ) := by exact_mod_cast Finset.card_pos.2 ⟨[], mem_wds.2 (Nat.zero_le _)⟩
  unfold c0; positivity

namespace Md

open Classical in
section

variable {m : Md} {v : VB m.s} {J : ℕ} {Ds : Finset Pos} {𝒲 : m.Om → ℝ≥0∞} (G : m.GW v 𝒲) {η : ℝ} {mw : ℕ} {r r' : ℤ} {S S₄ T₄ : ℝ}

variable (J 𝒲) in
/-- 一点处的导数的平方乘权。 -/
noncomputable def ptF (α : List (Fin 3)) (u : m.Om) (y : E3) : ℝ≥0∞ := ENNReal.ofReal ((m.s.D.lm ((m.s.L : ℝ) ^ J) α * (pw α (m.bJ J u) : E3 → ℝ) y) ^ 2) * 𝒲 u

include G in
lemma ptF_meas (α : List (Fin 3)) : Measurable (Function.uncurry (ptF J 𝒲 α)) :=
  ((((pw_joint α).comp (((m.bJ_meas J).comp measurable_fst).prodMk measurable_snd)).const_mul _).pow_const 2).ennreal_ofReal.mul (G.meas.comp measurable_fst)

include G in
lemma ptF_meas1 (α : List (Fin 3)) (y : E3) : Measurable fun u => ptF J 𝒲 α u y :=
  (((((ev_meas_at y).comp ((pw_meas α).comp (m.bJ_meas J)))).const_mul _).pow_const 2).ennreal_ofReal.mul G.meas

include G in
/-- 由各点的二阶矩得到 `b_P` 的二阶矩。 -/
theorem bQ_of_pt {P : Blk} {A : ℝ} (hA : 0 ≤ A) (h : ∀ x ∈ bx2 ((m.s.L : ℝ) ^ J) (ct m.s.L P), ∀ α : List (Fin 3), α.length ≤ m.s.N + 5 →
      ∫⁻ u, ENNReal.ofReal ((m.s.D.lm ((m.s.L : ℝ) ^ J) α * (pw α (m.bJ J u) : E3 → ℝ) x) ^ 2) * 𝒲 u ∂m.P ≤ ENNReal.ofReal (A * ZZ 𝒲)) :
    ∫⁻ u, ENNReal.ofReal ((m.lo J Ds).bQ (m.bJ J u) P ^ 2) * 𝒲 u ∂m.P ≤ ENNReal.ofReal (c0 m.s * A * ZZ 𝒲) := by
  obtain ⟨hC0, hC⟩ := (bn_sob m.s.D (m.s.N + 2)).choose_spec
  set C := (bn_sob m.s.D (m.s.N + 2)).choose with hCd
  set t := (m.s.L : ℝ) ^ J with ht
  have ht0 : 0 < t := by have := m.s.L0; positivity
  have hZ := G.ZZ_pos
  set z : E3 := ct m.s.L P with hz
  have h1 : ∀ u, ENNReal.ofReal ((m.lo J Ds).bQ (m.bJ J u) P ^ 2) * 𝒲 u ≤ ENNReal.ofReal (C * t⁻¹ ^ 3) * ∫⁻ y in bx2 t z, ENNReal.ofReal (sq2 m.s.D (m.s.N + 5) t (m.bJ J u) y) * 𝒲 u := fun u => by
    rw [lintegral_mul_const' _ _ (ne_top_of_le_ne_top ENNReal.one_ne_top (G.le1 u)), ← mul_assoc]
    exact mul_le_mul_left (hC t ht0 z (m.bJ J u)) _
  have e1 : ∀ u y, ENNReal.ofReal (sq2 m.s.D (m.s.N + 5) t (m.bJ J u) y) * 𝒲 u = ∑ α ∈ wds (m.s.N + 5), ptF J 𝒲 α u y := fun u y => by
    rw [sq2, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, Finset.sum_mul]; rfl
  have hj' : Measurable (Function.uncurry fun (u : m.Om) (y : E3) => ∑ α ∈ wds (m.s.N + 5), ptF J 𝒲 α u y) := Finset.measurable_sum _ fun α _ => ptF_meas G α
  have h1' : ∀ u, ENNReal.ofReal ((m.lo J Ds).bQ (m.bJ J u) P ^ 2) * 𝒲 u ≤ ENNReal.ofReal (C * t⁻¹ ^ 3) * ∫⁻ y in bx2 t z, ∑ α ∈ wds (m.s.N + 5), ptF J 𝒲 α u y := fun u => by
    have := h1 u; simp only [e1] at this; exact this
  refine (lintegral_mono h1').trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap hj'.aemeasurable]
  have h2 : ∀ y ∈ bx2 t z, ∫⁻ u, ∑ α ∈ wds (m.s.N + 5), ptF J 𝒲 α u y ∂m.P ≤ ENNReal.ofReal ((wds (m.s.N + 5)).card * A * ZZ 𝒲) := fun y hy => by
    rw [lintegral_finsetSum _ fun α _ => ptF_meas1 G α y]
    refine (Finset.sum_le_sum fun α hα => h y hy α (mem_wds.1 hα)).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]; congr 1; ring
  refine (mul_le_mul_right (setLIntegral_mono measurable_const h2) _).trans (le_of_eq ?_)
  rw [setLIntegral_const, bx2_vol ht0, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [c0, ← hCd]; field_simp

/-- 每步的边距。 -/
noncomputable def mar (m : Md) (J mw k : ℕ) (d : ℝ) : ℤ := ⌈d⌉ + 5 * (m.s.L : ℤ) ^ J + (2 * m.s.L ^ (J + 1) + k * ((140 + Cn m.s * mw) * m.s.L ^ (J + 1)) : ℕ)

lemma pt_reg {P : Blk} (hP : ∀ k, |ctr m.s.L P k| ≤ r') {x : E3} (hx : x ∈ bx2 ((m.s.L : ℝ) ^ J) (ct m.s.L P)) (i : Fin 3) : |x i| ≤ r' + 2 * (m.s.L : ℝ) ^ J := by
  have h1 := Set.mem_pi.1 hx i (mem_univ _)
  have h2 : |((ctr m.s.L P i : ℤ) : ℝ)| ≤ r' := by exact_mod_cast hP i
  have h3 : |x i - ((ctr m.s.L P i : ℤ) : ℝ)| ≤ 2 * (m.s.L : ℝ) ^ J := by
    rw [abs_le]
    have a1 : ((ctr m.s.L P i : ℤ) : ℝ) - 2 * (m.s.L : ℝ) ^ J ≤ x i := h1.1
    have a2 : x i ≤ ((ctr m.s.L P i : ℤ) : ℝ) + 2 * (m.s.L : ℝ) ^ J := h1.2
    constructor <;> linarith
  have := abs_sub_abs_le_abs_sub (x i) ((ctr m.s.L P i : ℤ) : ℝ)
  linarith

include G in
/-- **一步。** -/
theorem S_step (H : m.Hy J Ds 𝒲 (ww m J mw) η r S S₄ T₄) (hJ : J ≤ m.s.J) (Sm' : SM (v.low J Ds)) (M : SMw (v.low J Ds) η mw) (hr : 2 * (r + 1) ≤ m.s.ρ₀) (hρ : 0 ≤ m.s.ρ₀) (hR : (m.s.M : ℝ) + 1 ≤ m.Rg)
    (h : HΔ m.s) (hN : 2 ≤ m.s.N) (k : ℕ) {d : ℝ} (hd : Cdec m.s h (m.s.N + 5) * (m.s.L : ℝ) ^ J ≤ d) (hr' : r' + mar m J mw k d ≤ r) {κ : ℝ} (hκ : 0 < κ) :
    ∀ P ∈ (m.lo J Ds).Cs, (∀ i, |ctr m.s.L P i| ≤ r') → ∫⁻ u, ENNReal.ofReal ((m.lo J Ds).bQ (m.bJ J u) P ^ 2) * 𝒲 u ∂m.P ≤
      ENNReal.ofReal (c0 m.s * PTd v J Ds 𝒲 h (m.s.N + 5) d κ (VBd v J Ds 𝒲 mw S S₄ T₄ k) * ZZ 𝒲) := fun P _ hP => by
  have hL0 := m.s.L0
  set t := (m.s.L : ℝ) ^ J with ht
  have ht0 : 0 < t := by positivity
  have hC1 := (Cdec_spec m.s h (m.s.N + 5)).1
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hδ := G.δ_nonneg
  have hZ := G.ZZ_pos
  have hl : 0 ≤ Real.log (2 / ZZ 𝒲) := Real.log_nonneg (by rw [le_div_iff₀ hZ]; linarith [G.ZZ_le])
  have hPT : 0 ≤ PTd v J Ds 𝒲 h (m.s.N + 5) d κ (VBd v J Ds 𝒲 mw S S₄ T₄ k) := by
    have := NBd_nonneg (m := m) (v := v) (J := J) (Ds := Ds) (Cg := Cdec m.s h (m.s.N + 5) / Mc' m.s h (m.s.N + 5)) (K := 2 * δδ v 𝒲) hκ.le (VBd_nonneg G H hρ k)
    unfold PTd; positivity
  -- 边距
  have hmr : ((r' : ℤ) : ℝ) + (d + 5 * t + (r1 (m.lo J Ds) + k * Dw (m.lo J Ds) mw : ℕ)) ≤ r := by
    have h1 : ((r' + mar m J mw k d : ℤ) : ℝ) ≤ r := by exact_mod_cast hr'
    have h2 : ((mar m J mw k d : ℤ) : ℝ) = (⌈d⌉ : ℤ) + 5 * t + (r1 (m.lo J Ds) + k * Dw (m.lo J Ds) mw : ℕ) := by
      have e : r1 (m.lo J Ds) + k * Dw (m.lo J Ds) mw = 2 * m.s.L ^ (J + 1) + k * ((140 + Cn m.s * mw) * m.s.L ^ (J + 1)) := rfl
      rw [e]; unfold mar; rw [ht]; push_cast; ring
    have h3 := Int.le_ceil d
    push_cast at h1 h2 ⊢
    linarith
  have hrM : (r : ℝ) ≤ m.s.M := by
    have h1 := m.s.hM
    have h2 : 0 ≤ r := by have := H.S0; by_contra h3; push Not at h3
                          have h4 := hP 0; have h5 := abs_nonneg (ctr m.s.L P 0)
                          have h6 : (r' : ℝ) ≤ r := by have : (0 : ℝ) ≤ (r1 (m.lo J Ds) + k * Dw (m.lo J Ds) mw : ℕ) := Nat.cast_nonneg _
                                                       linarith
                          have h7 : r' ≤ r := by exact_mod_cast h6
                          omega
    have h3 : r ≤ m.s.M := by omega
    exact_mod_cast h3
  have hnn : (0 : ℝ) ≤ (r1 (m.lo J Ds) + k * Dw (m.lo J Ds) mw : ℕ) := Nat.cast_nonneg _
  refine bQ_of_pt G hPT fun x hx α hα => ?_
  have hxb := pt_reg hP hx
  refine pt_sq G H hJ Sm' M hr hρ hR h hN (m.s.N + 5) k α hα hd (fun y hy i => ?_) (fun a ha i => ?_) hκ
  · have h1 := (norm_le_pi_norm (y - x) i).trans hy
    rw [Pi.sub_apply, Real.norm_eq_abs] at h1
    have h2 := abs_sub_abs_le_abs_sub (y i) (x i); have h3 := hxb i
    linarith
  · have h1 := (norm_le_pi_norm ((ct (m.lo J Ds).L ⟨(m.lo J Ds).J, a⟩ : E3) - x) i).trans (Finset.mem_filter.1 ha).2
    rw [Pi.sub_apply, Real.norm_eq_abs] at h1
    have h1' : |((zJ (m.lo J Ds) a i : ℤ) : ℝ) - x i| ≤ d + 3 * t := h1
    have h2 := abs_sub_abs_le_abs_sub ((zJ (m.lo J Ds) a i : ℤ) : ℝ) (x i); have h3 := hxb i
    have h4 : |((zJ (m.lo J Ds) a i : ℤ) : ℝ)| + (r1 (m.lo J Ds) + k * Dw (m.lo J Ds) mw : ℕ) ≤ r := by linarith
    exact_mod_cast h4

end

end Md

end FC

end Flow

end ConformalPhi4
