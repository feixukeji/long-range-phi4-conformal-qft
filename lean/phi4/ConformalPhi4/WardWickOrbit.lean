import ConformalPhi4.WardWickBasis

/-! Pass the estimate for the principal column to the reindexed space
of anchored activities. The reference cost is now linear in ε. -/
open MeasureTheory Finset Filter
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 1100000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open BMS.Wick
variable (H : A.Critical g m) (he : P.A*ε ≤ 1)
  (j : Power) {z : E3} (hy : y.lev = 0) (hz : z ∈ cube y.pos)
variable (E : Operators A g m C B k y)
  {v : A.V y} {w : A.V (parentMark P.L y)}
  (hv : v.val = wickData A g m k y z j)
  (hw : w.val = wickData A g m (k+1) (parentMark P.L y) ((P.L:ℝ)⁻¹ • z) j)

def WickReady (A : D.Dynamics P ε) : Prop :=
  (∃ K' CL' G', LocalEstimates N.K₁ K' P.Kv CL' P.A (4*P.κ) (2*P.κ') P.c (1/8) G'
    6 P.L (by decide) ε (D.center P.L ε) 0 A.J.D A.J.M) ∧
  Weights.factor P.CL P.cL * D.center P.L ε ≤ 1/2 ∧ P.A*ε ≤ 1

open Topology in
theorem wick_ready (D : DCutoff) (hp : P.sourceAt) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ A : D.Dynamics P ε, A.WickReady := by
  obtain ⟨K',CL',G',e,he,h⟩ := hp
  have hs := eventually_power_le (Weights.factor P.CL P.cL * P.A)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ)<1)
  filter_upwards [hs,eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds he),
    Volume.vacuum_small P] with ε h₁ h₂ h₃ A
  refine ⟨⟨K',CL',G',h _ ⟨A.S.small.range.1,h₂⟩ _ A.S.range _ _⟩,?_,h₃.1⟩
  refine (mul_le_mul_of_nonneg_left A.S.range.2 (Weights.factor_bounds P.CL P.clp).1.le).trans ?_
  simpa [Real.rpow_one,mul_assoc] using h₁

def vectorPrice (P : Plan N) (j : Power) : ℝ :=
  let U := ceiling N.K₁ ((P.L:ℝ)^4)
  let r := noiseCost P.K₀ P.κ' j.degree
  let F := Weights.factor P.CL P.cL
  (P.L:ℝ)^5 * (r*U*P.CL*2*2 + U*(32*F)) * P.A

lemma vectorPrice_pos (P : Plan N) (j : Power) : 0 < vectorPrice P j := by
  have h := zero_lt_one.trans P.L1
  have ht := ceiling_pos N.kp.le (by positivity : (0:ℝ) ≤ (P.L:ℝ)^4)
  have hp := cost_pos P.K₀ _ j.degree P.κ'p
  have hf := (Weights.factor_bounds P.CL P.clp).1
  have ha := P.Ap
  have hc := P.Cp
  unfold vectorPrice; dsimp; positivity

variable (hr : A.WickReady)

include hr in
theorem expense_bound :
    let b := D.center P.L ε
    expense P.L j P.K₀ P.κ' ((A.J.D.C : E3 → ℝ) 0) ((A.J.D.Cp : E3 → ℝ) 0) A.S.rg.t
      P.CL b (ENNReal.ofReal (32 * (Weights.factor P.CL P.cL * b^2))) ≤
      ENNReal.ofReal (vectorPrice P j * ε) := by
  intro b
  let U := ceiling N.K₁ ((P.L:ℝ)^4)
  let r := noiseCost P.K₀ P.κ' j.degree
  let F := Weights.factor P.CL P.cL
  have hL := zero_lt_one.trans P.L1
  have ht : 0 < U := ceiling_pos N.kp.le (by positivity)
  have hp : 0 < r := cost_pos _ _ _ P.κ'p
  have hf : 0 < F := (Weights.factor_bounds _ P.clp).1
  have hc := P.Cp
  have he := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have hb : 0 < b := A.S.pos
  have hb' : b ≤ 1 := A.S.range.2.trans hr.2.2
  have h₁ := reference_cost P.L1.le he A.c_bound j
  have h₂ := reference_cost P.L1.le he A.J.cp_bound j
  have h₃ : ENNReal.ofReal (32 * (F * b^2)) ≤ ENNReal.ofReal (32*(F*b)) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (show b^2 ≤ b by nlinarith) hf.le) (by norm_num))
  refine le_trans (b := ENNReal.ofReal ((P.L:ℝ)^5 * (r * U * (P.CL*b) * 2 * 2 + U * (32*(F*b))))) ?_ ?_
  · conv_rhs => rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add (by positivity) (by positivity),
                  ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
                  ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul hp.le,ENNReal.ofReal_mul ht.le,
                  ENNReal.ofReal_ofNat]
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h₁ zero_le) zero_le) zero_le) zero_le)
      (mul_le_mul h₂ h₃ zero_le zero_le)) zero_le
  · apply ENNReal.ofReal_le_ofReal
    change _ ≤ (P.L:ℝ)^5 * (r*U*P.CL*2*2 + U*(32*F)) * P.A * ε
    linarith only [mul_le_mul_of_nonneg_left (show b ≤ P.A*ε from A.S.range.2)
      (show 0 ≤ (P.L:ℝ)^5 * (r*U*P.CL*2*2 + U*(32*F)) by positivity)]

lemma next_couplings {L σ : ℕ} {hσ : 2 ≤ σ} {K₁ e : ℝ}
    {D : CovarianceData K₁ σ L e} (M : FluctuationLaw D) (ho : Odd L)
    (u : StepInput σ hσ) (v : WeightedKernels) :
    let u' := concreteStep L ho (scalingDimension e) D.cov M.P id v u
    Weights.next M u = (u'.g,u'.m) := by
  dsimp only [Weights.next,concreteStep,stepRCoef,id]
  simp only [show -(2 * scalingDimension e) = -(3-e)/2 by unfold scalingDimension; ring]
  rfl

include H hy hz hw in
theorem Critical.lead_eq :
    relabelRemainder P.L 0 1 (lead A.J.M (A.input g m k) y z j) =
      rate P.L ε j • w.val := by
  refine (lead_layer hy hz P.odd A.J.M (A.input g m k) j).trans ?_
  rw [hw,wickData,show A.input g m (k+1) = _ from H.step k,A.next]
  exact congrArg (fun gm : ℂ × ℂ => rate P.L ε j • atom (hσ := A.S.rg.hσ) (parentMark P.L y)
    ((P.L:ℝ)⁻¹ • z) j gm.1 gm.2 ((A.J.D.C : E3 → ℝ) 0))
    (next_couplings A.J.M P.odd (A.input g m k) A.J.v)

include H E hy hz hv hw hr in
theorem Critical.main_column :
    Anchored.starNorm (E.main v - rate P.L ε j • w) ≤ vectorPrice P j * ε := by
  obtain ⟨o,_,ho⟩ := E.realize v
  have hline : (fun X => (A.representative v X).toFun) =
      atom y z j (A.input g m k).g (A.input g m k).m ((A.J.D.C : E3 → ℝ) 0) := (rep_eq v).trans hv
  have hs := (P.est ε ⟨A.S.small.range.1,A.S.small.bms⟩ _ A.S.range A.J.D A.J.M).2.1
  have hi : (up (L := P.L) y).lev = 1 := by simp [up,hy]
  have hd : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith [A.S.small.range.2]
  obtain ⟨K',CL',G',h₁⟩ := hr.1
  have h₂ := Weights.estimates A.local_est hs P.κp.le A.alpha_nonneg
    (by norm_num : (0:ℝ) ≤ 1/64) (by norm_num) (H.adm k) hi P.clp A.S.pos
    (A.S.range.2.trans hr.2.2) hr.2.1
  obtain ⟨hu,hb⟩ := global_step o.line hy hz hline A.local_est h₁ P.κp.le P.κ'p
    A.S.pos P.cp hd (H.couplings hr.2.2 k) h₂.2
  have heq : (E.main v - rate P.L ε j • w).val =
      relabelRemainder P.L 0 1 (o.line.bare - lead A.J.M (A.input g m k) y z j) := by
    change (E.main v).val - rate P.L ε j • w.val = _
    rw [ho,o.main_eq,← H.lead_eq j hy hz hw]
    funext X φ
    simp only [relabelRemainder,Pi.sub_apply]
    split <;> simp
  apply (ENNReal.ofReal_le_ofReal_iff (mul_pos (vectorPrice_pos P j) A.S.small.range.1).le).mp
  rw [Anchored.star_eq,heq,relabelRemainder_globalZeroNorm P.odd.pos _ _
    (fun X hx => (hu X hx).fixed.smooth 0)]
  exact hb.trans (expense_bound j hr)

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
