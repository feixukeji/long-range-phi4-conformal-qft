/-
插入 `∫_x φ⁴`：近处能量的一致界。
-/
import ConformalPhi4.FamF

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

/-- 单位块上的能量。 -/
noncomputable def e4 (p : Pos) (φ : Sm) : ℝ := ∫ y in cb ⟨0, p⟩, (φ : E3 → ℝ) y ^ 4

lemma e4_nonneg (p : Pos) (φ : Sm) : 0 ≤ e4 p φ := integral_nonneg fun _ => by positivity

section

variable {s : SD}

lemma e4_loc (P : CPar) (p : Pos) (φ : Sm) : e4 p φ = (fsp P s.L s.odd).loc ⟨0, p⟩ (FSp.cV 1 0 0) φ := by
  rw [loc_val]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have h : (fsp P s.L s.odd).evj 0 y φ = (φ : E3 → ℝ) y := by
    show (s.L : ℝ) ^ (((0 : ℕ) : ℝ) * P.dφ) * (φ : E3 → ℝ) ((s.L : ℝ) ^ 0 • y) = _
    simp
  simp only [h]; ring

lemma good1 : Good 1 1 1 0 0 := ⟨le_rfl, le_rfl, by norm_num, by norm_num⟩

variable (v : VB s)

/-- 插入的界的常数。 -/
noncomputable def cE : ℝ := 2 * ((8 * (2 / v.g₀ * Real.exp (FSp.Cst v.A₀ v.g₀ v.P.h)) + |FSp.Cup 1 0 0 0 1 v.P.h| * Real.exp (FSp.Cst v.A₀ v.g₀ v.P.h)))

lemma cE_pos : 0 < cE v := by
  have := v.g0; unfold cE; positivity

/-- **插入 `∫_x φ⁴` 的界。** -/
theorem e4_bd (p : Pos) : (fld v.P s.L s.odd).Bd {⟨0, p⟩} (fun φ => e4 p φ * ∏ x ∈ {(⟨0, p⟩ : Blk)}, Real.exp (-v.B.V x φ)) (cE v) := by
  set F := fld v.P s.L s.odd with hF
  set E : FSp F := fsp v.P s.L s.odd with hE
  set x : Blk := ⟨0, p⟩ with hx
  have hA := A0_nonneg v
  have hg := v.g0
  have hh : 0 < E.h := E.h_pos
  have hc1 : FSp.Coef x (FSp.cV 1 0 0) 1 := good1.coef one_pos x
  have hc2 := (v.good x.lev).coef v.g0 x
  have eV : v.B.V x = E.loc x (FSp.cV (v.gk x.lev) (v.μk x.lev) (v.ck x.lev)) := funext fun φ => v.Veq x φ
  have e4e : e4 p = E.loc x (FSp.cV 1 0 0) := funext fun φ => e4_loc (s := s) v.P p φ
  simp only [Finset.prod_singleton]
  set H : Sm → Sm → ℂ → ℂ := fun φ g z => E.locC x (FSp.cV 1 0 0) φ g z * Complex.exp (-E.locC x (FSp.cV (v.gk x.lev) (v.μk x.lev) (v.ck x.lev)) φ g z) with hH
  have hHd : ∀ φ g, Differentiable ℂ (H φ g) := fun φ g => (FSp.locC_entire zero_le_one hc1 φ g).mul (FSp.locC_entire hA hc2 φ g).neg.cexp
  have hHr : ∀ φ g (t : ℝ), (((e4 p (φ + t • g) * Real.exp (-v.B.V x (φ + t • g)) : ℝ)) : ℂ) = H φ g t := fun φ g t => by
    rw [hH, e4e, eV]; simp only [FSp.locC_real]; push_cast; rfl
  have hN1 : F.NiceN 2 {x} (e4 p) := by rw [e4e]; exact FSp.loc_nice zero_le_one hc1 2
  have hN2 : F.NiceN 2 {x} (v.B.V x) := by rw [eV]; exact FSp.loc_nice hA hc2 2
  refine ⟨⟨fun φ ψ h => ?_, hN1.meas.mul hN2.meas.neg.exp, fun φ T' => ?_⟩, fun φ g hg1 => ?_⟩
  · rw [hN1.loc φ ψ h, hN2.loc φ ψ h]
  · have h1 : F.Nice {x} (e4 p) := by rw [e4e]; exact FSp.loc_nice2 zero_le_one hc1
    exact (h1.mul (v.B.nice_V x).neg.exp).sm φ T'
  · simp only [hHr]
    have hgx : F.p x g ≤ 1 := hg1 x (Finset.mem_singleton_self _)
    set C := FSp.Cst v.A₀ v.g₀ v.P.h with hC
    set Y := E.h ^ 4 * E.q x φ with hY
    have hY0 : 0 ≤ Y := by have := FSp.q_nonneg (E := E) x φ; positivity
    have hb : ∀ z : ℂ, ‖z‖ ≤ 2 → ‖H φ g z‖ ≤ 8 * (2 / v.g₀ * Real.exp C) + |FSp.Cup 1 0 0 0 1 v.P.h| * Real.exp C := fun z hz => by
      rw [hH]; simp only
      rw [norm_mul, Complex.norm_exp, Complex.neg_re]
      have h1 := FSp.upper (E := E) (x := x) (A4 := 1) (A2 := 0) (A1 := 0) (A0 := 0) hc1 zero_le_one (by intro y _; simp [FSp.cV]) (by intro y _; simp [FSp.cV]) (by intro y _; simp [FSp.cV]) (by intro y _; simp [FSp.cV]) one_pos (φ := φ) hgx hz
      have h2 := FSp.stab (E := E) v.g0 (v.good x.lev).lo (v.good x.lev).hi (v.good x.lev).c2 (v.good x.lev).c0 (φ := φ) hgx hz
      have h3 : ‖E.locC x (FSp.cV 1 0 0) φ g z‖ ≤ 8 * Y + |FSp.Cup 1 0 0 0 1 v.P.h| := h1.trans (by
        have : FSp.Cup 1 0 0 0 1 E.h ≤ |FSp.Cup 1 0 0 0 1 v.P.h| := le_abs_self _
        rw [hY]; nlinarith)
      have h4 : Real.exp (-(E.locC x (FSp.cV (v.gk x.lev) (v.μk x.lev) (v.ck x.lev)) φ g z).re) ≤ Real.exp C * Real.exp (-(v.g₀ / 2 * Y)) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
        have : v.g₀ / 2 * E.h ^ 4 * E.q x φ - C ≤ _ := h2
        rw [hY]; linarith
      refine (mul_le_mul h3 h4 (Real.exp_pos _).le (by positivity)).trans ?_
      have h5 : Y * Real.exp (-(v.g₀ / 2 * Y)) ≤ 2 / v.g₀ := by
        have h6 := Real.add_one_le_exp (v.g₀ / 2 * Y)
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        have h7 : Y ≤ 2 / v.g₀ * (v.g₀ / 2 * Y + 1) := by
          have : 2 / v.g₀ * (v.g₀ / 2 * Y + 1) = Y + 2 / v.g₀ := by field_simp
          rw [this]; have : 0 < 2 / v.g₀ := by positivity
          linarith
        exact h7.trans (mul_le_mul_of_nonneg_left h6 (by positivity))
      have h60 : 0 ≤ v.g₀ / 2 * Y := by positivity
      have h6 : Real.exp (-(v.g₀ / 2 * Y)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h7 : 0 ≤ |FSp.Cup 1 0 0 0 1 v.P.h| := abs_nonneg _
      have h8 := Real.exp_pos C
      calc _ = Real.exp C * (8 * (Y * Real.exp (-(v.g₀ / 2 * Y))) + |FSp.Cup 1 0 0 0 1 v.P.h| * Real.exp (-(v.g₀ / 2 * Y))) := by ring
        _ ≤ Real.exp C * (8 * (2 / v.g₀) + |FSp.Cup 1 0 0 0 1 v.P.h| * 1) := by gcongr
        _ = _ := by ring
    refine (JetN.Jn_entire (hHd φ g) (by positivity) hb _).trans ?_
    have h1 : 1 ≤ ∏ x ∈ ({x} : Finset Blk), F.G x φ := by simpa using F.prod_G_mono (Finset.empty_subset {x}) φ
    exact le_mul_of_one_le_right (cE_pos v).le h1

/-- **引理 15.7 用于 `∫_x φ⁴`**，常数与位置无关。 -/
theorem InsD.insE {v : VB s} (I : InsD v) : ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Pos, ∃ c : ℝ, c ≤ C ∧ ∀ (g : Gm s) (w : V0d v g), InsP w.vb (e4 p) {⟨0, p⟩} c C I.θ := by
  have h1 := I.si.θ_lt; have h3 := I.si.θ_pos; have h4 := I.si.Cp_ge; have h5 := v.se.M1
  set C := (I.Cp + 2 ^ 16 * (1 - I.θ)⁻¹) * ((v.M₁ ^ 2) ^ 1 * cE v) * I.θ⁻¹ ^ (2 * 1 + 2) with hC
  have hC0 : 0 ≤ C := by
    have : 0 < 1 - I.θ := by linarith
    have := cE_pos v
    positivity
  refine ⟨C, hC0, fun p => ?_⟩
  have hcn : Conn (Tch s.L) {(⟨0, p⟩ : Blk)} := Step.conn_singleton _ _
  have e : ∀ q : Pos, Bulk.C157 I.Cp I.θ v.M₁ (cE v) {(⟨0, q⟩ : Blk)} = C := fun q => by rw [Bulk.C157, Bulk.n0, Finset.card_singleton]
  obtain ⟨c₀, h0, h2⟩ := Bulk.lemma_15_7 v.fl v.est I.estT v.R2 v.sm I.si v.se (cE_pos v) hcn (e4_bd v p)
  rw [e] at h0 h2
  refine ⟨max c₀ 0, max_le ((le_abs_self _).trans h0) hC0, fun g w => ⟨le_max_right _ _, hC0, h3.le, fun Om V0 hD j K hj hK h Φ hΦ => ?_⟩⟩
  obtain ⟨a1, a2⟩ := h2 Om V0 hD j K hj hK h Φ hΦ
  refine ⟨a1, le_trans ?_ a2⟩
  have a3 : 0 ≤ v.B.ZO Om V0 (e4 p) j Φ / v.B.Zi Om V0 j Φ := div_nonneg (ZO_nonneg (e4_nonneg p) j Φ) a1.le
  have e := abs_max_sub_max_le_abs (v.B.ZO Om V0 (e4 p) j Φ / v.B.Zi Om V0 j Φ) c₀ 0
  rw [max_eq_left a3] at e
  exact e

end

end FC

end Flow

end ConformalPhi4
