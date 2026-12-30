import ConformalPhi4.WardLayerSeries

/-! 引理 9.6，同层体气体的比值及任意穷竭下的极限。 -/

open Finset Filter Topology
namespace ConformalPhi4.BMS
open Flow Flow.FC Tiling Step GasLog Cluster Polymer Ins Extraction Classical
noncomputable section
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ} {Λ X : Finset Blk} {i : ℕ}

namespace Orbit
variable (O : Orbit P e)

def layerOut (Λ X : Finset Blk) :=
  gOut (Tch P.L) Λ (fun x => Real.exp (-O.bulk.V x 0)) (fun Y => O.bulk.K Y 0) X

def layerRatio (Λ X : Finset Blk) := O.layerOut Λ X / O.layerOut Λ ∅

def infiniteRatio (i : ℕ) (X : Finset Blk) :=
  Real.exp ((∑ x ∈ X, O.bulk.V x 0) - ∑' Y, O.holeTerm i X Y)

theorem layerOut_eq (hx : X ⊆ Λ) : O.layerOut Λ X =
    Real.exp (-(∑ x ∈ Λ \ X, O.bulk.V x 0)) *
      Xi (Tch P.L) O.gasActivity (Λ \ nbr (Tch P.L) Λ X) := by
  have h : (fun Y => (∏ x ∈ Y, Real.exp (-O.bulk.V x 0))⁻¹ * O.bulk.K Y 0) = O.gasActivity := by
    funext Y
    rw [← prod_inv_distrib,mul_comm,gasActivity]
    congr 1
    exact prod_congr rfl fun x _ => by rw [Real.exp_neg,inv_inv]
  rw [layerOut,gOut_eq (tch_refl P.odd.pos) (fun _ => (Real.exp_pos _).ne') _ hx,h,
    ← Real.exp_sum,sum_neg_distrib]

theorem layer_log (he : P.A*e ≤ 1) (hv : P.coeff*e ≤ Real.log 2)
    (hsmall : P.zeroCoeff*e^2 ≤ 1/4) (hΛ : ∀ x ∈ Λ, x.lev = i) (hx : X ⊆ Λ) :
    0 < O.layerRatio Λ X ∧ Real.log (O.layerRatio Λ X) =
      (∑ x ∈ X, O.bulk.V x 0) - holeLog (Tch P.L) Λ O.gasActivity (nbr (Tch P.L) Λ X) := by
  have hH := O.layer_hyp he hv hsmall hΛ
  have hp : ∀ A ⊆ Λ, 0 < Xi (Tch P.L) O.gasActivity A := fun A ha =>
    Xi_pos (a := fun Y _ => O.gasActivity Y) hH A ha
  have h₁ := hp (Λ \ nbr (Tch P.L) Λ X) sdiff_subset
  have h₂ := hp Λ subset_rfl
  have h₃ := mul_pos (Real.exp_pos (-(∑ x ∈ Λ \ X, O.bulk.V x 0))) h₁
  have h₄ := mul_pos (Real.exp_pos (-(∑ x ∈ Λ, O.bulk.V x 0))) h₂
  have hn : nbr (Tch P.L) Λ ∅ = ∅ := by simp [nbr]
  rw [layerRatio,O.layerOut_eq hx,O.layerOut_eq (empty_subset _),hn,sdiff_empty]
  refine ⟨div_pos h₃ h₄,?_⟩
  rw [Real.log_div h₃.ne' h₄.ne',Real.log_mul (Real.exp_pos _).ne' h₁.ne',
    Real.log_mul (Real.exp_pos _).ne' h₂.ne',Real.log_exp,Real.log_exp,holeLog]
  linarith only [sum_sdiff hx (f := fun x => O.bulk.V x 0)]

theorem ratio_limit (he : P.A*e ≤ 1) (hv : P.coeff*e ≤ Real.log 2)
    (hsmall : P.zeroCoeff*e^2 ≤ 1/4) (hx : ∀ x ∈ X, x.lev = i)
    {α : Type*} {l : Filter α} (V : α → Finset Blk)
    (hV : ∀ n, ∀ x ∈ V n, x.lev = i) (hex : ∀ x : Blk, x.lev = i → ∀ᶠ n in l, x ∈ V n) :
    Tendsto (fun n => O.layerRatio (V n) X) l (𝓝 (O.infiniteRatio i X)) := by
  have ht := O.holeLog_limit he hv hsmall hx V hV hex
  refine ((tendsto_const_nhds (x := ∑ x ∈ X, O.bulk.V x 0)).sub ht).rexp.congr' ?_
  have ha : ∀ᶠ n in l, X ⊆ V n :=
    (eventually_all_finset X).mpr fun x hx' => hex _ (hx _ hx')
  filter_upwards [ha] with n hn
  obtain ⟨hp,hlog⟩ := O.layer_log he hv hsmall (hV n) hn
  exact (congrArg Real.exp hlog).symm.trans (Real.exp_log hp)

end Orbit

def Plan.holeCost (P : Plan N) := P.coeff + 6 * P.zeroCoeff

lemma Plan.holeCost_pos (P : Plan N) : 0 < P.holeCost :=
  add_pos P.coeff_pos (mul_pos (by norm_num) P.zeroCoeff_pos)

private lemma small_ratio {x : ℝ} {n : ℕ} (hp : 0 < x) (hs : 0 ≤ e) (hc : P.holeCost*e ≤ Real.log 2/2)
    (hl : |Real.log x| ≤ n * (P.holeCost*e)) :
    x ≤ 2^n ∧ |x-1| ≤ 2^n * (2/Real.log 2 * P.holeCost * e) := by
  have h := (le_abs_self _).trans (hl.trans (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg n)))
  have h₂ := Real.log_pos one_lt_two
  refine ⟨?_,?_⟩
  · rw [← Real.log_le_log_iff hp (by positivity),Real.log_pow]
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  · have h₀ : Real.log 1 ≤ n * (Real.log 2/2) := by rw [Real.log_one]; positivity
    have he := exp_close hp one_pos h h₀ (u := P.holeCost * e)
      (by rw [Real.log_one,sub_zero]; exact hl) (mul_nonneg P.holeCost_pos.le hs)
    exact he.trans_eq (by ring)

/-- 单洞的值界。有限盒与极限的误差都是 O_L(ε) 乘 2^|X|。 -/
theorem Plan.layer_bounds (P : Plan N) :
    ∃ C > 0, ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ (O : Orbit P e) (i : ℕ) (X : Finset Blk),
      (∀ x ∈ X, x.lev = i) →
      (∀ Λ : Finset Blk, (∀ x ∈ Λ, x.lev = i) → X ⊆ Λ →
        0 < O.layerRatio Λ X ∧ O.layerRatio Λ X ≤ 2^X.card ∧
        |O.layerRatio Λ X - 1| ≤ 2^X.card * (C*e)) ∧
      (0 < O.infiniteRatio i X ∧ O.infiniteRatio i X ≤ 2^X.card ∧
        |O.infiniteRatio i X - 1| ≤ 2^X.card * (C*e)) ∧
      ∀ V : ℕ → Finset Blk, (∀ n, ∀ x ∈ V n, x.lev = i) →
        (∀ x : Blk, x.lev = i → ∀ᶠ n in atTop, x ∈ V n) →
        Tendsto (fun n => O.layerRatio (V n) X) atTop (𝓝 (O.infiniteRatio i X)) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨2/Real.log 2 * P.holeCost,mul_pos (by positivity) P.holeCost_pos,?_⟩
  filter_upwards [P.eventually_vacuum,ev_pow P.A 1 one_pos,ev_pow (4*P.zeroCoeff) 2 (by norm_num),
      ev_pow (2*P.holeCost/Real.log 2) 1 one_pos,self_mem_nhdsWithin] with e hv ha hq hc he
  change 0 < e at he
  rw [Real.rpow_one] at ha
  rw [Real.rpow_two] at hq
  rw [Real.rpow_one,div_mul_eq_mul_div,div_le_one hl] at hc
  have hs : P.zeroCoeff * e^2 ≤ 1/4 := by linarith
  have hm : P.holeCost * e ≤ Real.log 2/2 := by linarith
  intro O i X hx
  have he₁ : e ≤ 1 := O.S.sm.range.2.trans (by norm_num)
  have hV : |∑ x ∈ X, O.bulk.V x 0| ≤ X.card*(P.coeff*e) :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun x _ => O.V_zero x)).trans_eq
      (by rw [sum_const,nsmul_eq_mul]))
  have hcost (z : ℝ) (hz : |z| ≤ X.card * (6 * (P.zeroCoeff*e^2))) :
      |(∑ x ∈ X, O.bulk.V x 0) - z| ≤ X.card * (P.holeCost * e) := by
    refine (abs_sub _ _).trans ((add_le_add hV hz).trans ?_)
    rw [← mul_add,Plan.holeCost]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left (show e^2 ≤ e by nlinarith) P.zeroCoeff_pos.le]
  have hf := O.holeTerm_summable ha hv.1 hs hx
  refine ⟨fun Λ hΛ hX => ?_,?_, fun V hV hex => O.ratio_limit ha hv.1 hs hx V hV hex⟩
  · obtain ⟨hp,hlog⟩ := O.layer_log ha hv.1 hs hΛ hX
    refine ⟨hp,small_ratio hp he.le hm ?_⟩
    rw [hlog,← O.holeTerm_sum ha hv.1 hs hΛ]
    exact hcost _ ((abs_sum_le_sum_abs _ _).trans (O.holeTerm_abs ha hv.1 hs hΛ hX))
  · have hp : 0 < O.infiniteRatio i X := Real.exp_pos _
    refine ⟨hp,small_ratio hp he.le hm ?_⟩
    rw [Orbit.infiniteRatio,Real.log_exp]
    exact hcost _ ((norm_tsum_le_tsum_norm hf.1.norm).trans (by simpa [Real.norm_eq_abs] using hf.2))

end
end ConformalPhi4.BMS
