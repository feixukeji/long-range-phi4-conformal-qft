/-
**引理 14.2(b)**：`‖u‖⁺ ≤ 1/4` 时 `‖f_{(k)}(u) - f(u)‖ ≤ C(ε, L) L^{-2k}`。

两组协方差各自满足 [2] 的估计（附录 B），彼此按引理 14.1(d) 相差 `δ`；结论是一步映射的四个分量
各差 `O(δ)`，常数与 `δ`（即与 `k`）、与 `u` 无关。
-/
import ConformalPhi4.PairTwo

open Finset MeasureTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling JetN PolFun ConformalPhi4.Lattice Cluster FSp

attribute [local irreducible] Dg

open Classical in
section

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] {L : ℕ} {F : Fld 𝔽 L}
  {E : FSp F} {T : Crd E} {p : Par} {K_S : ℝ}

/-- 含一个定点、至多两个块的聚合物的个数。 -/
lemma card_two (hL : 0 < L) {i : ℕ} (Λ : Finset Blk) (y : Blk) :
    (((Λ.powerset.filter fun X => y ∈ X).filter fun X => IsPoly L i X ∧ X.card ≤ 2).card : ℝ) ≤ Dg L := by
  have h1 := card_small_le hL (i := i) (x := y)
    (S := (Λ.powerset.filter fun X => y ∈ X).filter fun X => IsPoly L i X ∧ X.card ≤ 2) fun X hX => by
      obtain ⟨h1, h2, h3⟩ := mem_filter.1 hX
      exact ⟨h2.1, by omega, h2.2, (mem_filter.1 h1).2⟩
  exact Nat.cast_le.2 (h1.trans (two_pow_le_Dg L))

/-- 至多两个块的活动度的加权和。 -/
lemma sum_two (hL : 0 < L) {i : ℕ} (Λ : Finset Blk) (y : Blk) {M c : ℝ} (hM : 1 ≤ M) (hc : 0 ≤ c) :
    ∑ X ∈ Λ.powerset.filter (fun X => y ∈ X), M ^ X.card * (if IsPoly L i X ∧ X.card ≤ 2 then c else 0) ≤
      Dg L * (M ^ 2 * c) := by
  have h1 : ∑ X ∈ Λ.powerset.filter (fun X => y ∈ X), M ^ X.card * (if IsPoly L i X ∧ X.card ≤ 2 then c else 0) =
      ∑ X ∈ (Λ.powerset.filter fun X => y ∈ X).filter (fun X => IsPoly L i X ∧ X.card ≤ 2), M ^ X.card * c := by
    rw [sum_filter (s := Λ.powerset.filter fun X => y ∈ X)]
    refine sum_congr rfl fun X _ => ?_
    by_cases hX : IsPoly L i X ∧ X.card ≤ 2
    · rw [if_pos hX, if_pos hX]
    · rw [if_neg hX, if_neg hX, mul_zero]
  rw [h1]
  have h2 : ∀ X ∈ (Λ.powerset.filter fun X => y ∈ X).filter (fun X => IsPoly L i X ∧ X.card ≤ 2),
      M ^ X.card * c ≤ M ^ 2 * c := fun X hX =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (mem_filter.1 hX).2.2) hc
  refine (sum_le_sum h2).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_two hL Λ y) (by positivity)

namespace Dat

variable [MeasurableAdd₂ 𝔽] [MeasurableSMul₂ ℝ 𝔽]

/-- 引理 14.2(b) 中只含常数的条件：`L` 充分大，`P`、`Q e^{-V}`、`R` 的界充分小，`Rr` 充分大。 -/
structure Small (L : ℕ) (p : Par) (a : ℝ) : Prop where
  hM : (Real.exp 4 * (8 * (64 * 2 ^ 10))) ^ 9 ≤ (L : ℝ) ^ 5
  ha : Dg L * (Real.exp 4 * (8 * (64 * 2 ^ 10))) ^ 9 * (Dg L * (((L : ℝ) ^ 5) ^ 2 * p.kQ) + p.κR) +
    Step.Ex (Dg L) (64 * 2 ^ 10) p.cP (TwoHyp.ρP p.n p.Rr) (8 * (L : ℝ) ^ 5) ≤ a
  hDa : Dg L * a ≤ 1

set_option maxHeartbeats 2000000 in
/-- **引理 14.2(b)。** -/
theorem lemma_14_2_b (hodd : Odd L) (hL : 180 ≤ L) (hB2 : E.B2) (hp : p.Ok E K_S) {a : ℝ} (ha : Small L p a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Dat E T p,
      |gn T q.P (q.ζ true) q.U (q.D true) - gn T q.P (q.ζ false) q.U (q.D false)| ≤ C * q.δ ∧
      |μn T q.P (q.ζ true) q.U (q.D true) - μn T q.P (q.ζ false) q.U (q.D false)| ≤ C * q.δ ∧
      (E.cwn q.U (q.D true)).Nr (E.cwn q.U (q.D false)) (C * q.δ) ∧
      ∃ ρ : Finset Blk → ℝ,
        (∀ Z, IsPoly L 1 Z → F.BdN p.n Z (fun φ => Rn T q.P (q.ζ true) q.U (q.D true) Z φ -
          Rn T q.P (q.ζ false) q.U (q.D false) Z φ) (ρ Z)) ∧
        ∀ Λ : Finset Blk, (∀ l ∈ Λ, l.lev = 1) → ∀ l,
          ∑ Z ∈ Λ.powerset.filter (fun Z => l ∈ Z), ((L : ℝ) ^ 5) ^ Z.card * ρ Z ≤ C * q.δ := by
  have hL0 := hodd.pos
  have hB := hp.B0
  have hkQ := hp.kQ0
  have hcP := hp.cP0
  obtain ⟨C₂, m, η, hC₂, htwo⟩ := two (T := T) hodd hB2 hp
  obtain ⟨hgn, hμn⟩ := ugμ (T := T) hL0 hB2 hp
  obtain ⟨Mg, hMg0, hMg⟩ := hgn.nn δn
  obtain ⟨Mμ, hMμ0, hMμ⟩ := hμn.nn δn
  obtain ⟨Mp, hMp0, hMp⟩ := (uCp (T := T) hp).nn δn
  obtain ⟨Bw, hBw0, hBw⟩ := ucw (T := T) hL0 hp
  set B1 := Bw + p.B with hB1
  have hB10 : 0 ≤ B1 := by positivity
  obtain ⟨CQ, eQ, hCQ, hQd⟩ := QV_diff (E := E) hL0 hB2 hp.g0 p.A hB10 p.n
  set M0 := Mg + Mμ + Mp with hM0
  have hM00 : 0 ≤ M0 := by positivity
  set M1 := M0 + 100 * (M0 ^ 2 + M0 ^ 3) + Bw with hM1
  have hM10 : 0 ≤ M1 := by positivity
  have hBM : Bw ≤ M1 := by
    have : 0 ≤ M0 + 100 * (M0 ^ 2 + M0 ^ 3) := by positivity
    rw [hM1]; linarith
  set W := (L : ℝ) ^ 5 with hW
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL0
  have hW1 : 1 ≤ W := one_le_pow₀ hL1
  have hDg : (1 : ℝ) ≤ Dg L := by exact_mod_cast Nat.one_le_two_pow.trans (two_pow_le_Dg L)
  have ha0 : 0 ≤ a := by
    refine le_trans ?_ ha.ha
    have h1 := hp.κ0
    have h2 := TwoHyp.ρP_nonneg p.n hp.R2
    unfold Step.Ex
    positivity
  -- 第 1 层的 `Q e^{-V'}` 之差的常数
  set c2 := CQ * M1 * 2 with hc2
  have hc20 : 0 ≤ c2 := by positivity
  refine ⟨Mg + Mμ + Bw + a * C₂ + Dg L * (W ^ 2 * c2), by positivity, ?_⟩
  intro q
  have h := q.h
  have hδ := q.δn
  have hδ0 := q.δ0
  set C := Mg + Mμ + Bw + a * C₂ + Dg L * (W ^ 2 * c2) with hC
  have hx1 : 0 ≤ a * C₂ := mul_nonneg ha0 hC₂.le
  have hx2 : 0 ≤ Dg L * (W ^ 2 * c2) := by positivity
  have hle : ∀ {x : ℝ}, x ≤ C → x * q.δ ≤ C * q.δ := fun hx => mul_le_mul_of_nonneg_right hx hδ
  refine ⟨(hMg q).d.trans (hle (by linarith)), (hMμ q).d.trans (hle (by linarith)),
    (hBw q).2.mono (hle (by linarith)), ?_⟩
  -- `K'` 之差
  set τ := (C₂ * q.δ)⁻¹ with hτ
  have hτ0 : 0 < τ := by positivity
  obtain ⟨hTwo, hE0⟩ := htwo q τ hτ0 (by rw [hτ, mul_inv_cancel₀ (by positivity)])
  have hK : ∀ Z, IsPoly L 1 Z → F.BdN p.n Z (fun φ => Kn T q.P (q.ζ true) q.U (q.D true) Z φ -
      Kn T q.P (q.ζ false) q.U (q.D false) Z φ)
      (TwoHyp.kD L (2 ^ 10) p.cP (TwoHyp.ρP p.n p.Rr) (StepHyp.kX L p q.r) Z * (C₂ * q.δ)) := by
    intro Z hZ
    have h1 := (hTwo.next_pair (E0 := fun b => E0 T q.P (q.ζ b) q.U (q.D b)) hτ0 hodd hcP.le (by norm_num) hp.R2
      h.hE0 hE0 hZ).df
    refine Fld.BW.mono h1 fun φ => le_of_eq ?_
    rw [hτ, div_inv_eq_mul]; ring
  -- `Q e^{-V'}` 之差
  have hQ : ∀ Z, F.BdN p.n Z (fun φ => E.QV 1 Z (E.cwn q.U (q.D true)) (gn T q.P (q.ζ true) q.U (q.D true))
      (μn T q.P (q.ζ true) q.U (q.D true)) φ - E.QV 1 Z (E.cwn q.U (q.D false)) (gn T q.P (q.ζ false) q.U (q.D false))
      (μn T q.P (q.ζ false) q.U (q.D false)) φ) (if IsPoly L 1 Z ∧ Z.card ≤ 2 then c2 * q.δ else 0) := by
    intro Z
    by_cases hc : IsPoly L 1 Z ∧ Z.card ≤ 2
    · have hg : ∀ b, |gn T q.P (q.ζ b) q.U (q.D b)| ≤ B1 := fun b =>
        ((Good.A0 hp.g0 (h.good1 b)).2.trans hp.AB).trans (by rw [hB1]; linarith)
      have hmo : ∀ b, (E.cwn q.U (q.D b)).Ok B1 := fun b => by
        have ho := (hBw q).1 b
        have hb : Bw ≤ B1 := by rw [hB1]; linarith
        have hb' : ∀ {x y : ℝ}, 0 ≤ y → x ≤ Bw * y → x ≤ B1 * y := fun hy hx => hx.trans (mul_le_mul_of_nonneg_right hb hy)
        exact ⟨ho.Cm, ho.m1, ho.m2, ho.m3, fun x => (ho.C_le x).trans hb, fun x => hb' (by positivity) (ho.C_sub x),
          ho.s1, ho.s2, ho.s3, fun x hx => hb' (by positivity) (ho.l1 x hx), fun x hx => hb' (by positivity) (ho.l2 x hx),
          fun x hx => hb' (by positivity) (ho.l3 x hx)⟩
      have hn := (near_of hδ ((hMg q).mono hδ (by rw [hM0]; linarith : Mg ≤ M0))
        ((hMμ q).mono hδ (by rw [hM0]; linarith : Mμ ≤ M0)) ((hMp q).mono hδ (by rw [hM0]; linarith : Mp ≤ M0))).mono
        (mul_le_mul_of_nonneg_right (by rw [hM1]; linarith : _ ≤ M1) hδ)
      have h1 := hQd 1 Z (E.cwn q.U (q.D true)) (E.cwn q.U (q.D false)) _ _ _ _ (M1 * q.δ) (mul_nonneg hM10 hδ)
        (hmo true) (hmo false) ((hBw q).2.mono (mul_le_mul_of_nonneg_right hBM hδ))
        (hg true) (hg false) (h.good1 true) (h.good1 false) hn 0 0
      simp only [zero_add, sub_self] at h1
      rw [if_pos hc]
      refine Fld.BW.mono h1 fun φ => le_of_eq ?_
      have e1 : F.PX Z (0 : 𝔽) = 0 := sum_eq_zero fun x _ => map_zero _
      rw [e1, hc2]; ring
    · have hz : ∀ (c : CW) (g μ : ℝ) φ, E.QV 1 Z c g μ φ = 0 := by
        intro c g μ φ
        rw [QV]
        split_ifs with hX2
        · rw [Qf_big (by by_contra h3; exact hc ⟨hX2, by omega⟩), zero_mul]
        · rfl
      simp only [hz, sub_self, if_neg hc]
      exact Fld.BW.zero _ _ fun φ => by rw [zero_mul]
  refine ⟨fun Z => TwoHyp.kD L (2 ^ 10) p.cP (TwoHyp.ρP p.n p.Rr) (StepHyp.kX L p q.r) Z * (C₂ * q.δ) +
    if IsPoly L 1 Z ∧ Z.card ≤ 2 then c2 * q.δ else 0, fun Z hZ => ?_, fun Λ hΛ l => ?_⟩
  · have h1 := Fld.BW.sub (hK Z hZ) (hQ Z)
    have e1 : (fun φ => Rn T q.P (q.ζ true) q.U (q.D true) Z φ - Rn T q.P (q.ζ false) q.U (q.D false) Z φ) =
        fun φ => (Kn T q.P (q.ζ true) q.U (q.D true) Z φ - Kn T q.P (q.ζ false) q.U (q.D false) Z φ) -
          (E.QV 1 Z (E.cwn q.U (q.D true)) (gn T q.P (q.ζ true) q.U (q.D true)) (μn T q.P (q.ζ true) q.U (q.D true)) φ -
            E.QV 1 Z (E.cwn q.U (q.D false)) (gn T q.P (q.ζ false) q.U (q.D false))
              (μn T q.P (q.ζ false) q.U (q.D false)) φ) := by
      funext φ; rw [Rn, Rn]; ring
    rw [e1]
    exact Fld.BW.mono h1 fun φ => le_of_eq (by ring)
  · -- 求和
    set κ := Dg L * (W ^ 2 * p.kQ) + p.κR with hκ
    have hκ0 : 0 ≤ κ := by have := hp.κ0; positivity
    have hk0 : ∀ X, 0 ≤ StepHyp.kX L p q.r X := fun X => add_nonneg (by split_ifs; exacts [hkQ.le, le_rfl]) (h.r0 X)
    have hs := Flow.kD_sum (L := L) (i := 0) (A := Λ) (k := StepHyp.kX L p q.r) (cP := p.cP) (CH := 2 ^ 10)
      hodd hL hcP.le (by norm_num) (TwoHyp.ρP_nonneg p.n hp.R2) (M := W) (κ := κ) (a := a) ha.hM hk0
      (fun X hX => by rw [StepHyp.kX, if_neg fun h => hX h.1, (h.rp X hX).2, add_zero]) hκ0
      (fun B hB y => by
        have e1 : ∀ X : Finset Blk, W ^ X.card * StepHyp.kX L p q.r X =
            W ^ X.card * (if IsPoly L 0 X ∧ X.card ≤ 2 then p.kQ else 0) + W ^ X.card * q.r X := fun X => by
          rw [StepHyp.kX, mul_add]
        simp only [e1]
        rw [sum_add_distrib]
        exact add_le_add (sum_two hL0 B y hW1 hkQ.le) (h.rsum B hB y)) ha.ha ha.hDa hΛ l
    have h2 := sum_two hL0 (i := 1) Λ l hW1 (mul_nonneg hc20 hδ)
    have e2 : ∀ Z : Finset Blk, W ^ Z.card * (TwoHyp.kD L (2 ^ 10) p.cP (TwoHyp.ρP p.n p.Rr) (StepHyp.kX L p q.r) Z * (C₂ * q.δ) +
        if IsPoly L 1 Z ∧ Z.card ≤ 2 then c2 * q.δ else 0) =
        W ^ Z.card * TwoHyp.kD L (2 ^ 10) p.cP (TwoHyp.ρP p.n p.Rr) (StepHyp.kX L p q.r) Z * (C₂ * q.δ) +
          W ^ Z.card * (if IsPoly L 1 Z ∧ Z.card ≤ 2 then c2 * q.δ else 0) := fun Z => by ring
    simp only [e2]
    rw [sum_add_distrib, ← sum_mul]
    have h3 := mul_le_mul_of_nonneg_right hs (mul_nonneg hC₂.le hδ)
    have h4 : 0 ≤ (Mg + Mμ + Bw) * q.δ := by positivity
    calc _ ≤ a * (C₂ * q.δ) + Dg L * (W ^ 2 * (c2 * q.δ)) := add_le_add h3 h2
      _ ≤ C * q.δ := by rw [hC]; linarith

end Dat

end

end Flow

end ConformalPhi4
