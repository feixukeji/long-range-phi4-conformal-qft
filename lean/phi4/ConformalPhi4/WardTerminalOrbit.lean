import ConformalPhi4.WardTerminal
import ConformalPhi4.WardBudget
import ConformalPhi4.BMSRegCost

/-! 引理 9.6 的有限体积对数估计，实例化零场与全部数值条件。 -/

open Finset Filter Topology
namespace ConformalPhi4.BMS
open Flow Flow.FC Tiling Step Bulk GasLog Jet ConformalPhi4.Lattice Classical
noncomputable section
attribute [local irreducible] Dg

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}

theorem Orbit.reg_zero (O : Orbit P e) (B : Thresholds P) (Λ : Finset Blk) :
    O.bulk.Reg B.C₁ Λ 0 := by
  intro x _ _ f hf
  have hc : CReg O.S.par (P.coeff*e) 0 0 ≤ B.C₁ := by
    apply le_trans _ (B.hC O.S)
    have hk := O.S.par.κ0
    have ha := mul_nonneg P.coeff_pos.le O.S.sm.range.1.le
    unfold CReg
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) zero_le_two) (by positivity) (by positivity)
    · simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
      positivity
    · simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_add]
      exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) ha) (Even.pow_nonneg (by decide : Even 4) _))
  refine le_trans (G_exp (P := O.S.par) P.odd (half_pos O.S.pos) (O.good x.lev) x
    (φ := 0) (s := 0) (q := 0) ?_ ?_ hf) hc
  · intro y _; change |(0:ℝ)| ≤ _; simp
  · intro l _ _ y _; rw [map_zero]; change |(0:ℝ)| ≤ _; simp

private lemma rho_large {D : ℝ} (hd : 1 ≤ D) :
    2 * D * (16 / (128 * D) * Real.exp 1) ≤ 1 := by
  have h₁ := Real.add_one_le_exp (-(1 / 2) : ℝ)
  have h₂ : Real.exp (-(1 / 2)) * Real.exp (1 / 2) = 1 := by rw [← Real.exp_add]; simp
  have h₃ : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
  have h₄ : Real.exp (1 / 2) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have h₅ : Real.exp 1 ≤ 4 := by rw [h₃]; nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hp := zero_lt_one.trans_le hd
  field_simp
  linarith

theorem Plan.terminal_parameters (P : Plan N) :
    ∃ (B : Thresholds P) (W r K : ℝ), 0 < K ∧ 0 < r ∧
      (↑(2*Dg P.L):ℝ) * (16/r*Real.exp 1) ≤ 1 ∧
      ∀ᶠ e in 𝓝[>] (0:ℝ), P.A * e ≤ 1 ∧ 2 < P.radius e ∧
        SmallEnd P.L B.C₁ W (K*e^(1/4:ℝ)) r ∧
        ∃ M a, SmallI2 P.L (P.bulkCoeff * e^(1/2:ℝ)) (2 ^ Dg P.L)
          (P.bulkCoeff * e^(1/4:ℝ)) (ρR (P.radius e)) W M a (K*e^(1/4:ℝ)) := by
  obtain ⟨B⟩ := P.thresholds
  let D : ℝ := Dg P.L
  let r := 128 * D
  have hd : 1 ≤ D := one_le_Dg
  have hdp := zero_lt_one.trans_le hd
  have hr : 0 < r := by unfold r; positivity
  let W := max (8*D*(Real.exp 4 * 2 ^ Dg P.L)^217) (r * 2 ^ (2 * Dg P.L) * B.C₁)
  have hw : 8 * Dg P.L * (Real.exp 4 * 2 ^ Dg P.L) ^ 217 ≤ W := le_max_left _ _
  obtain ⟨K,hk,h⟩ := ward_budget P.L P.bulkCoeff_pos.le P.ext_pos hw
  refine ⟨B,W,r,K,hk,hr,?_,?_⟩
  · rw [Nat.cast_mul,Nat.cast_ofNat]
    exact rho_large hd
  filter_upwards [h,ev_pow P.A 1 one_pos,ev_pow (4*K) (1/4) (by norm_num),
    self_mem_nhdsWithin] with e h₁ hA h₂ he
  change 0 < e at he
  rw [Real.rpow_one] at hA
  obtain ⟨hr',_,M,a,hs⟩ := h₁
  have hEnd : SmallEnd P.L B.C₁ W (K*e^(1/4:ℝ)) r := by
    refine ⟨B.C₁_ge,?_,le_max_right _ _,by positivity,?_⟩
    · change 32*D ≤ 128*D
      linarith only [hd]
    · linarith only [h₂]
  exact ⟨hA,hr',hEnd,M,a,hs⟩

/-- 所有层、所有允许铺砌上，用同一个常数控制双洞对数比的二阶喷射。 -/
theorem Plan.terminal_cross (P : Plan N) :
    ∃ C > 0, ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ (O : Orbit P e) (Om : ℕ → Finset (Fin 3 → ℤ))
      (V0 : Blk → Sm → ℝ) (i : ℕ) (f : Sm), Levels P.L Om →
      (∀ x, O.fldO.Nice {x} (V0 x)) → (∀ x ∈ tl P.L Om i, O.fldO.p x f ≤ 1) →
      ∀ X ⊆ tl P.L Om i, ∀ Y ⊆ tl P.L Om i, Disjoint X Y →
      ∀ d : ℕ, (∀ Z ∈ bridges (Tch P.L) (tl P.L Om i) (nbr (Tch P.L) (tl P.L Om i) X)
        (nbr (Tch P.L) (tl P.L Om i) Y), d ≤ 2*Z.card) →
      let r := fun A (s : ℝ) => Real.log (O.bulk.holeRatio Om V0 i A (s • f))
      let u := fun s => ((r (X∪Y) s - r X s - r Y s : ℝ) : ℂ)
      Jet.D2at u 0 ∧ Jet.J u 0 ≤ X.card * (C * e^(1/4:ℝ)) / 2^d := by
  obtain ⟨B,W,r,K,hk,hr,hD,h⟩ := P.terminal_parameters
  let D : ℝ := Dg P.L
  have hdp : 0 < D := zero_lt_one.trans_le one_le_Dg
  let C := 2*D*(6*K*(16/r*Real.exp 1))
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with e h₁ he
  change 0 < e at he
  obtain ⟨hA,hr',hEnd,M,a,hs⟩ := h₁
  intro O Om V0 i f hl hv hf X hX Y hY hdis d hsep
  have hjet := terminal_cross_jet O.isFlow (O.est hA) hr' hl hs hEnd hD hv
    (O.reg_zero B _) hf hX hY hdis hsep
  simp only [zero_add] at hjet
  refine ⟨hjet.1,hjet.2.trans (div_le_div_of_nonneg_right ?_ (by positivity))⟩
  have hc := card_nbr (T := Tch P.L) (Λ := tl P.L Om i) (D := 2 * Dg P.L)
    (fun x hx => deg_tl hl i hx) hX
  have hc' : ((nbr (Tch P.L) (tl P.L Om i) X).card:ℝ) ≤ 2 * D * X.card := by
    unfold D; exact_mod_cast hc
  exact (mul_le_mul_of_nonneg_right hc' (by positivity)).trans_eq (by unfold C; ring)

end
end ConformalPhi4.BMS
