/-
由红外截断函数 `χ(·/β)` 造出区域与单位块势能，`β → ∞` 时常数一致。
-/
import ConformalPhi4.WtPot
import ConformalPhi4.ModelCov
import ConformalPhi4.Cutoff

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

/-- 截断函数的轮廓。 -/
structure Prof (χ : R3 → ℝ) (δ DD Mx : ℝ) : Prop where
  cont : Continuous χ
  nn : ∀ x, 0 ≤ χ x
  bd : ∀ x, χ x ≤ Mx
  one : ∀ x, ‖x‖ < δ → χ x = 1
  zero : ∀ x, DD < ‖x‖ → χ x = 0
  δ0 : 0 < δ
  D0 : 0 < DD

/-- `θ(y) = χ(y/β)`。 -/
noncomputable def thb (χ : R3 → ℝ) (β : ℝ) (y : E3) : ℝ := χ (β⁻¹ • WithLp.toLp 2 y)

lemma toLp_ge (y : E3) : ‖y‖ ≤ ‖(WithLp.toLp 2 y : R3)‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  exact PiLp.norm_apply_le (WithLp.toLp 2 y : R3) i

lemma toLp_le (y : E3) : ‖(WithLp.toLp 2 y : R3)‖ ≤ 2 * ‖y‖ := by
  rw [EuclideanSpace.norm_eq]
  have h1 : ∀ i, ‖(WithLp.toLp 2 y : R3) i‖ ^ 2 ≤ ‖y‖ ^ 2 := fun i => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm y i) 2
  have h2 : ∑ i, ‖(WithLp.toLp 2 y : R3) i‖ ^ 2 ≤ (2 * ‖y‖) ^ 2 := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => h1 i).trans ?_
    simp; nlinarith [sq_nonneg ‖y‖]
  exact (Real.sqrt_le_sqrt h2).trans (le_of_eq (Real.sqrt_sq (by positivity)))

variable {χ : R3 → ℝ} {δ DD Mx : ℝ} (H : Prof χ δ DD Mx)

include H in
lemma Prof.thb_cont (β : ℝ) : Continuous (thb χ β) := by
  have h0 : Continuous fun y : E3 => (WithLp.toLp 2 y : R3) := PiLp.continuous_toLp 2 _
  exact H.cont.comp ((continuous_const_smul β⁻¹).comp h0)

include H in
lemma Prof.thb_one {β : ℝ} (hβ : 0 < β) {y : E3} (hy : 2 * ‖y‖ < β * δ) : thb χ β y = 1 := by
  refine H.one _ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hβ), inv_mul_lt_iff₀ hβ]
  exact (toLp_le y).trans_lt hy

include H in
lemma Prof.thb_zero {β : ℝ} (hβ : 0 < β) {y : E3} (hy : β * DD < ‖y‖) : thb χ β y = 0 := by
  refine H.zero _ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hβ), lt_inv_mul_iff₀ hβ]
  exact hy.trans_le (toLp_ge y)

/-- 任意半径的截断。 -/
lemma ex_cof {R T : ℝ} (hR : 0 ≤ R) (hT : 1 ≤ T) : ∃ K : CD.Cof, K.T = T ∧ ∀ x : E3, ‖x‖ < R → (K.χ : E3 → ℝ) x = 1 := by
  obtain ⟨C, -, h⟩ := ex_cut 0
  obtain ⟨a, b, -, -, h1, h2, -, -⟩ := h 0 R (R + 1) hR (by linarith)
  let one : Sm := ⟨fun _ => (1 : ℝ), (contDiff_const : ContDiff ℝ ∞ fun _ : E3 => (1 : ℝ))⟩
  refine ⟨⟨one - a, R + 1, by linarith, fun x hx => ?_, T, hT⟩, rfl, fun x hx => ?_⟩
  · show (1 : ℝ) - (a : E3 → ℝ) x = 0
    rw [h1 x (by rwa [sub_zero]), sub_self]
  · show (1 : ℝ) - (a : E3 → ℝ) x = 1
    rw [h2 x (by rw [sub_zero]; exact hx.le), sub_zero]

variable {s : SD} (v : VB s)

include H in
/-- **区域的构造。** -/
theorem ex_region : ∃ cM cu β₀ c₁ : ℝ, 0 ≤ cu ∧ 0 < β₀ ∧ 0 < c₁ ∧ ∀ β, β₀ ≤ β → ∃ (g : Gm s) (w : V0d v g), GmB g w cM cu ∧ (g.ρ₀ : ℝ) ^ (0.76 : ℝ) < (s.L : ℝ) ^ (g.J + 1) ∧
    c₁ * β ≤ g.ρ₀ ∧ β * DD ≤ g.M ∧ ∀ x, w.V0 x = Vw v.P s.odd (thb χ β) (v.gk 0) (v.μk 0) (v.ck 0) x := by
  have hδ := H.δ0; have hD := H.D0
  have hMx : 0 ≤ Mx := (H.nn 0).trans (H.bd 0)
  have hL1 := s.L1
  have hA := A0_nonneg v
  have hg0 := v.g0
  have hgd := v.good 0
  set cV := Mx * (v.A₀ ^ 2 / (2 * v.g₀) + v.A₀) with hcV
  have hcV0 : 0 ≤ cV := by positivity
  set cu := cV + Mx * (2 * v.A₀) with hcu
  refine ⟨4 * DD / δ + (s.L + 8), cu, 4 / δ, δ / 4, by positivity, by positivity, by positivity, fun β hβ => ?_⟩
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hβδ : 4 ≤ β * δ := by rwa [div_le_iff₀ hδ] at hβ
  -- 区域的大小
  set r : ℕ := ⌊β * δ / 2⌋₊ with hr
  have r1 : (r : ℝ) ≤ β * δ / 2 := Nat.floor_le (by positivity)
  have r2 : β * δ / 2 < r + 1 := Nat.lt_floor_add_one _
  have r3 : (1 : ℝ) ≤ r := by linarith
  have r4 : δ / 4 * β ≤ r := by linarith
  set M : ℕ := ⌈β * DD⌉₊ + r with hM
  have m1 : β * DD ≤ M := by rw [hM]; push_cast; linarith [Nat.le_ceil (β * DD), (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have m2 : (M : ℝ) ≤ β * DD + 1 + r := by rw [hM]; push_cast; linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ β * DD)]
  obtain ⟨J, j1, j2⟩ := ex_J hL1 r3
  have hT : (1 : ℝ) ≤ (s.L : ℝ) ^ (J + 1) := one_le_pow₀ hL1.le
  have j3 : (s.L : ℝ) ^ (J + 1) ≤ s.L * r := by rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left j1 (by linarith)
  set Mc : ℕ := ⌈(M : ℝ) + 3 + s.L * r⌉₊ with hMc
  have mc1 : (M : ℝ) + 3 + s.L * r ≤ Mc := Nat.le_ceil _
  have mc2 : (Mc : ℝ) ≤ (M : ℝ) + 4 + s.L * r := by linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (M : ℝ) + 3 + s.L * r)]
  obtain ⟨K, hKT, hKχ⟩ := ex_cof (R := (M : ℝ) + 1) (by positivity) hT
  have hLr : 0 ≤ (s.L : ℝ) * r := by positivity
  let g : Gm s :=
    { J := J
      ρ₀ := (r : ℤ)
      M := M
      Mc := Mc
      hM := by rw [hM]; push_cast; linarith [(Int.natCast_nonneg ⌈β * DD⌉₊)]
      hMc := by have : ((M + 1 : ℕ) : ℝ) ≤ Mc := by push_cast; linarith
                exact_mod_cast this
      K := K
      Rg := (M : ℝ) + 1
      hT := hKT
      hχ := hKχ
      cov := by linarith }
  have hθc := H.thb_cont β
  have hθ0 : ∀ y, 0 ≤ thb χ β y := fun y => H.nn _
  have hθM : ∀ y, thb χ β y ≤ Mx := fun y => H.bd _
  let w : V0d v g :=
    { V0 := fun x => Vw v.P s.odd (thb χ β) (v.gk 0) (v.μk 0) (v.ck 0) x
      V0n := fun x => Vw_nice v.P s.odd hθc hθ0 hθM hg0 hgd x
      V00 := fun x hx hk => by
        have e : v.B.V x = (fsp v.P s.L s.odd).loc x (FSp.cV (v.gk 0) (v.μk 0) (v.ck 0)) := funext fun φ => by rw [v.Veq x φ, hx]
        rw [e]
        refine Vw_one v.P s.odd fun y hy => H.thb_one hβ0 ?_
        have h1 : ‖y‖ ≤ (r : ℝ) / 2 + 1 / 2 := by
          refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
          obtain ⟨b1, b2⟩ := hy k
          have b3 : 2 * |((x.pos k : ℤ) : ℝ)| ≤ (r : ℝ) := by exact_mod_cast hk k
          have b4 := abs_le.1 (show |((x.pos k : ℤ) : ℝ)| ≤ (r : ℝ) / 2 by linarith)
          rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [b4.1, b4.2]
        linarith
      cV := cV
      cV0 := hcV0
      V0lo := fun x φ => Vw_lo v.P s.odd hθc hθ0 hθM hg0 hgd x φ }
  refine ⟨g, w, ⟨?_, ?_, ?_, le_rfl, ?_, ?_⟩, ?_, ?_, m1, fun x => rfl⟩
  · show (1 : ℤ) ≤ (r : ℤ); exact_mod_cast r3
  · show (Mc : ℝ) ≤ (4 * DD / δ + (s.L + 8)) * ((r : ℤ) : ℝ)
    have h1 : β * DD ≤ 4 * DD / δ * r := by
      have : β ≤ 4 / δ * r := by rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith
      calc β * DD ≤ 4 / δ * r * DD := mul_le_mul_of_nonneg_right this hD.le
        _ = _ := by ring
    push_cast; linarith
  · show (s.L : ℝ) ^ J ≤ ((r : ℤ) : ℝ); exact_mod_cast j1
  · show cV ≤ cu; rw [hcu]; linarith [mul_nonneg hMx (by positivity : 0 ≤ 2 * v.A₀)]
  · intro x hx φ
    refine (Vw_up v.P s.odd hθc hθ0 hθM hgd hx φ).trans (mul_le_mul_of_nonneg_right ?_ (by linarith [q4_nonneg x φ]))
    rw [hcu]; linarith
  · show (((r : ℤ) : ℝ)) ^ (0.76 : ℝ) < (s.L : ℝ) ^ (J + 1)
    refine lt_of_le_of_lt ?_ j2
    have : ((r : ℤ) : ℝ) = (r : ℝ) := by push_cast; rfl
    rw [this]
    exact (Real.rpow_le_rpow_of_exponent_le r3 (by norm_num : (0.76 : ℝ) ≤ 1)).trans (le_of_eq (Real.rpow_one _))
  · show δ / 4 * β ≤ ((r : ℤ) : ℝ); push_cast; exact r4

end FC

end Flow

end ConformalPhi4
