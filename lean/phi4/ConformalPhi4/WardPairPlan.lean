import ConformalPhi4.WardPairCross
import ConformalPhi4.WardPairCorner
import ConformalPhi4.WardModeCost

/-! Parameters for two simultaneous marks, fixed before the source
budget, the bare coupling and the location of either mark. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Polymer Classical
set_option maxHeartbeats 1400000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  {A : D.Dynamics P ε} {g m : ℝ} {n : ℕ} {k K : Family A} {y : Blk} {B : Finset Blk}
open Dynamics Joint
attribute [local irreducible] Dg


structure PairPlan (P : Plan N) where
  src : SourcePlan P
  β : ℝ
  CL : ℝ
  cL : ℝ
  es : ℝ
  er : ℝ
  bp : 0 < β
  cp : 0 < CL
  sp : 0 < es
  rp : 0 < er
  root : Dg P.L * (Joint.Pair.price P.L * β) ≤ 1
  budget : Joint.Pair.price P.L * β ≤ es/2

namespace PairPlan

structure Ready (U : PairPlan P) (D : DCutoff) (ε : ℝ) : Prop where
  source : U.src.Ready D ε
  mode : ModeReady P ε
  high : hRate P U.src.C₂ * ε^(1/4:ℝ) ≤ U.β/4
  low : doubleRate P U.src.K₂ U.src.C₂ * ε ≤ U.β/4
  extract : ∀ A : D.Dynamics P ε, A.OnShell P.κ P.K₀ U.CL P.G 11 ∧
    StepEstimates N.K₁ P.K₀ U.CL P.A P.κ P.κ' P.c U.cL U.es U.er 6 P.L (by decide)
      P.odd ε (D.center P.L ε) 11 ηB A.J.D A.J.M

theorem choose {J K K₂ : ℝ} (L : LocalSteps D P K K₂ J) (h₂ : 0 < K₂) :
    ∃ U : PairPlan P, ∀ᶠ ε in 𝓝[>] 0, U.Ready D ε := by
  obtain ⟨S,hS⟩ := SourcePlan.choose D L.large L.ten h₂ L.doubled L.source
  have ht : P.atWeight 11 := by rw [show (11:ℝ)=10+1 by norm_num]; exact L.eleven
  obtain ⟨CL,hCL,cL,_,es,hes,er,her,e₁,he₁,h₁⟩ := ht
  have hD := zero_lt_one.trans_le (one_le_Dg (L := P.L))
  have hp := Joint.Pair.price_pos P.odd
  let β := min ((Dg P.L:ℝ) * Joint.Pair.price P.L)⁻¹ (es/2 / Joint.Pair.price P.L)
  have hb : 0 < β := by unfold β; positivity
  have hr : (Dg P.L:ℝ) * (Joint.Pair.price P.L * β) ≤ 1 := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_pos hD hp).le).trans_eq
      (mul_inv_cancel₀ (mul_pos hD hp).ne')
  have hg : Joint.Pair.price P.L * β ≤ es/2 := by
    rw [mul_comm]; exact (le_div_iff₀ hp).mp (min_le_right _ _)
  let U : PairPlan P := ⟨S,β,CL,cL,es,er,hb,hCL,hes,by linarith,hr,hg⟩
  refine ⟨U,?_⟩
  have hq : 0 < U.β/4 := div_pos U.bp (by norm_num)
  filter_upwards [hS,mode_ready P,eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds he₁),
    eventually_power_le (hRate P S.C₂) hq (by norm_num : (0:ℝ)<1/4),
    eventually_power_le (doubleRate P S.K₂ S.C₂) hq (by norm_num : (0:ℝ)<1)]
    with ε hs hm hε hf ht
  exact ⟨hs,hm,by simpa using hf,by simpa using ht,fun A =>
    h₁ ε ⟨A.S.small.range.1,hε⟩ _ A.S.range A.J.D A.J.M⟩

variable {U : PairPlan P} (R : U.Ready D ε) (H : A.Critical g m)
    (hK : values K = A.bulkInput g m n)
include R H hK in
lemma Ready.gates :
    let S := U.src
    let a := totalCost P.L A.S.rg.h A.S.rg.t (2*P.κ) S.K₂ S.C₂ (D.center P.L ε) K 1
    a.1 ≤ ENNReal.ofReal (U.β/4) ∧ a.2 ≤ ENNReal.ofReal (U.β/4) := by
  intro S a
  have hm := Dynamics.field_mono (A := A) (f := values K) (by linarith [P.κp] : P.κ ≤ 2*P.κ)
  have ht := H.double_rate R.source.small n hK K S.cp S.kp
  have hf := (H.rates R.source.small n hK K S.cp).1
  simp only [stepCost,lineSize,norm_zero,ENNReal.ofReal_zero,zero_mul,add_zero] at hf ht
  simp only [a,totalCost,norm_one,ENNReal.ofReal_one,one_mul]
  exact ⟨(add_le_add hm le_rfl).trans (hf.trans (ENNReal.ofReal_le_ofReal R.high)),
    ht.trans (ENNReal.ofReal_le_ofReal R.low)⟩

def rate (U : PairPlan P) (t : ℝ) := 8/U.β *
    (Joint.Pair.responsePrice P.L P.K₀ U.CL U.es U.er * factorCost N.K₁ t)

lemma rate_pos (U : PairPlan P) (t : ℝ) : 0 < U.rate t :=
  mul_pos (div_pos (by norm_num) U.bp)
    (mul_pos (Joint.Pair.responsePrice_pos P.odd P.kp U.cp U.sp U.rp) (factorCost_pos _ _))

def cost (U : PairPlan P) (t : ℝ) := max (U.rate t) (U.rate t * (U.src.K₂*2)^2)

lemma cost_pos (U : PairPlan P) (t : ℝ) : 0 < U.cost t :=
  (U.rate_pos t).trans_le (le_max_left _ _)

end PairPlan
end
end ConformalPhi4.Volume
