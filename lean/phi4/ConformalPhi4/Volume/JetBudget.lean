import ConformalPhi4.Volume.SmallJets
import ConformalPhi4.Volume.StepJets

/-! A weight growing as the negative fourteenth root of the reference
coupling. At length 28 this pays for two full powers of that coupling. -/
open Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical

attribute [local irreducible] Dg fibreLoss

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε : ℝ} {A : D.Dynamics P ε}

def reserve (L : ℕ) : ℝ := 2 * (Dg L:ℝ) + 1

lemma reserve_one (L : ℕ) : 1 ≤ reserve L := by
  unfold reserve; linarith [show 0 ≤ (Dg L:ℝ) from Nat.cast_nonneg _]

lemma base_power (n : ℕ) (p : ℝ) (hn : (n:ℝ)/14 < p) (C : ℝ) :
    Tendsto (fun d : ℝ => latticeBase d ^ n * (C * d^p)) (𝓝[>] 0) (𝓝 0) := by
  have ht : 0 < -(1/14:ℝ)*n + p := by linarith
  have h := ((Real.continuousAt_rpow_const 0 _ (Or.inr ht.le)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))).const_mul C
  rw [Real.zero_rpow ht.ne',mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  change 0 < d at hd
  rw [Real.rpow_add hd,Real.rpow_mul_natCast hd.le]
  exact mul_left_comm _ _ _

theorem short_limit (P : Plan N) : Tendsto (shortBudget P) (𝓝[>] 0) (𝓝 0) := by
  have h := ((base_power 2 (1/2) (by norm_num) P.CL).add
    (base_power 2 (3/4-ηB) (by norm_num [ηB]) P.A)).add
    (base_power 8 (3/4-ηB) (by norm_num [ηB]) P.A)
  unfold shortBudget
  simpa only [zero_add,mul_add] using h

theorem disk_limit (P : Plan N) :
    Tendsto (fun d => smallCost P.L (latticeBase d) (diskRate (P.cL*d⁻¹)))
      (𝓝[>] 0) (𝓝 0) := by
  let C := 10*4^8*(2/P.cL)
  let M := 2*Real.exp 1*Real.exp 1
  have h := (base_power 8 1 (by norm_num) C).const_mul ((Dg P.L:ℝ)*M^8)
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun d => ?_)
  unfold smallCost diskRate M C
  dsimp only
  rw [Real.rpow_one,div_mul_eq_div_div,div_inv_eq_mul]
  simp only [mul_pow]
  ring

def nextBudget (P : Plan N) (d : ℝ) :=
  fluctBudget P.L (latticeBase d) (fibreLoss P.L) (P.CL*d^(1/4:ℝ)) (1/54)
    (shortBudget P d) (reserve P.L) + 2*smallCost P.L (latticeBase d) (diskRate (P.cL*d⁻¹))

theorem budget_small (P : Plan N) : ∀ᶠ d in 𝓝[>] (0:ℝ), nextBudget P d ≤ 1/54 := by
  let c := loadFactor (fibreLoss P.L)
  have h₁ := (short_limit P).const_mul (c^8)
  have h₂ := (base_power 1 (1/4) (by norm_num) P.CL).const_mul c
  have h₃ := ((h₁.add_const ((reserve P.L)⁻¹*(1/54))).add h₂).const_mul (Dg P.L:ℝ)
  have h₄ := h₃.add ((disk_limit P).const_mul 2)
  simp only [mul_zero,zero_add,add_zero,pow_one] at h₄
  have hp : 0 < reserve P.L := zero_lt_one.trans_le (reserve_one _)
  have he : (Dg P.L:ℝ)*((reserve P.L)⁻¹*(1/54)) < 1/54 := by
    rw [← mul_assoc,← div_eq_mul_inv,mul_lt_iff_lt_one_left (by norm_num : (0:ℝ)<1/54),
      div_lt_iff₀ hp]
    unfold reserve; linarith [show 0 ≤ (Dg P.L:ℝ) from Nat.cast_nonneg _]
  filter_upwards [h₄.eventually (ge_mem_nhds he)] with d hd
  unfold nextBudget fluctBudget
  rw [mul_comm (latticeBase d) (loadFactor _),mul_assoc (loadFactor _)]
  exact hd

structure Room (A : D.Dynamics P ε) : Prop where
  strong : Strong A (27*P.κ) (27*P.κ')
  small : P.A * ε ≤ 1
  disk : 1 < diskRadius A
  gap : reserve P.L * loadFactor (fibreLoss P.L)^9 ≤ latticeBase (D.center P.L ε)
  sum : nextBudget P (D.center P.L ε) ≤ 1/54
  weight : 2*(P.L:ℝ)^5 ≤ latticeBase (D.center P.L ε)
  radii : A.S.rg.t ≤ A.S.rg.h

theorem room_eventually (h : Boosted P 27) (D : DCutoff) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ A : D.Dynamics P e, Room A := by
  have hb : Tendsto latticeBase (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (by norm_num : -(1/14:ℝ) < 0)
  have hr := tendsto_rpow_neg_nhdsGT_zero (by norm_num : -(1/4:ℝ) < 0)
  have ht := (budget_small P).and ((hb.eventually (eventually_ge_atTop
    (reserve P.L * loadFactor (fibreLoss P.L)^9))).and
    ((hb.eventually (eventually_ge_atTop (2*(P.L:ℝ)^5))).and
    (hr.eventually (eventually_ge_atTop ((P.L:ℝ)/P.c)))))
  obtain ⟨d,hd,hlt⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ht
  have hd' : 0 < min d (min 1 P.cL) / P.A :=
    div_pos (lt_min hd (lt_min one_pos P.clp)) P.Ap
  filter_upwards [h.strong D,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd')] with e he ht' A
  have hl : P.A * e < min d (min 1 P.cL) := by
    rw [mul_comm]; exact (lt_div_iff₀ P.Ap).mp ht'
  obtain ⟨hd₁,hl⟩ := lt_min_iff.mp hl
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hl
  obtain ⟨h₃,h₄,h₅,h₆⟩ := hlt (show D.center P.L e ∈ Set.Ioo 0 d from
    ⟨A.S.pos,A.S.range.2.trans_lt hd₁⟩)
  refine ⟨he A,h₁.le,?_,h₄,h₃,h₅,?_⟩
  · rw [diskRadius,← div_eq_mul_inv,lt_div_iff₀ A.S.pos,one_mul]
    exact A.S.range.2.trans_lt h₂
  · change (P.L:ℝ)^((3+e)/4) ≤ P.c * (D.center P.L e)^(-(1/4):ℝ)
    refine le_trans (b := (P.L:ℝ)^ (1:ℝ)) (Real.rpow_le_rpow_of_exponent_le P.L1.le
      (by linarith [A.S.small.range.2])) ?_
    rw [Real.rpow_one,mul_comm]
    exact (div_le_iff₀ P.cp).mp h₆

end
end ConformalPhi4.Volume
