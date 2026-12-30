import ConformalPhi4.WardNoiseResponse
import ConformalPhi4.WardNoiseCorner
import ConformalPhi4.WardShiftEstimate

/-! Parameter order for a full step with source. No condition on the
mass of the source enters this choice. -/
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

structure SourcePlan (P : Plan N) where
  K₂ : ℝ
  C₂ : ℝ
  CL : ℝ
  cL : ℝ
  es : ℝ
  er : ℝ
  β : ℝ
  large : (4096:ℝ)^9 ≤ P.L
  kp : 0 < K₂
  cp : 0 < C₂
  hp : 0 < CL
  sp : 0 < es
  rp : 0 < er
  bp : 0 < β
  root : Dg P.L * (price P.L * β) ≤ 1
  budget : price P.L * β ≤ es/2

namespace SourcePlan
variable (S : SourcePlan P)

def OnOrbit (S : SourcePlan P) (A : D.Dynamics P ε) :=
  (∃ G, A.OnShell (2*P.κ) S.K₂ S.C₂ G (10+4)) ∧
  (∃ K₃ C₃ G₃, LocalEstimates N.K₁ K₃ P.Kv C₃ P.A (2*(2*P.κ)) (2*P.κ') P.c (1/8) G₃
    6 P.L (by decide) ε (D.center P.L ε) 0 A.J.D A.J.M) ∧
  A.OnShell P.κ P.K₀ S.CL P.G 10 ∧
  StepEstimates N.K₁ P.K₀ S.CL P.A P.κ P.κ' P.c S.cL S.es S.er 6 P.L (by decide)
    P.odd ε (D.center P.L ε) 10 ηB A.J.D A.J.M

structure Ready (S : SourcePlan P) (D : DCutoff) (ε : ℝ) : Prop where
  small : P.A*ε ≤ 1
  high : hRate P S.C₂ * ε^(1/4:ℝ) ≤ S.β/2
  low : doubleRate P S.K₂ S.C₂ * ε ≤ S.β/2
  orbit : ∀ A : D.Dynamics P ε, S.OnOrbit A

theorem choose (D : DCutoff) (hl : (4096:ℝ)^9 ≤ P.L) (hp : P.atWeight 10)
    {K₂ : ℝ} (h₂ : 0 < K₂) (hq : P.doubleAt (10+4) K₂) (hs : P.sourceAt) :
    ∃ S : SourcePlan P, ∀ᶠ ε in 𝓝[>] 0, S.Ready D ε := by
  obtain ⟨CL,hCL,cL,_,es,hes,er,her,e₁,he₁,h₁⟩ := hp
  obtain ⟨C₂,hC₂,_,_,_,_,_,_,e₂,he₂,h₂'⟩ := hq
  obtain ⟨K₃,C₃,G₃,e₃,he₃,h₃⟩ := hs
  have hD := zero_lt_one.trans_le (one_le_Dg (L := P.L))
  have hp' := price_pos P.odd
  let β := min ((Dg P.L:ℝ) * price P.L)⁻¹ (es/2 / price P.L)
  have hb : 0 < β := by unfold β; positivity
  have hr : (Dg P.L:ℝ) * (price P.L * β) ≤ 1 := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_pos hD hp').le).trans_eq
      (mul_inv_cancel₀ (mul_pos hD hp').ne')
  have hg : price P.L * β ≤ es/2 := by
    rw [mul_comm]; exact (le_div_iff₀ hp').mp (min_le_right _ _)
  let S : SourcePlan P := ⟨K₂,C₂,CL,cL,es,er,β,hl,h₂,hC₂,hCL,hes,by linarith,hb,hr,hg⟩
  refine ⟨S,?_⟩
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds he₁),
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds he₂),
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds he₃),
    eventually_power_le P.A one_pos (by norm_num : (0:ℝ) < 1),
    eventually_power_le (hRate P S.C₂) (half_pos S.bp) (by norm_num : (0:ℝ)<1/4),
    eventually_power_le (doubleRate P S.K₂ S.C₂) (half_pos S.bp) (by norm_num : (0:ℝ)<1)]
    with ε hε₁ hε₂ hε₃ ha hf ht
  refine ⟨by simpa using ha,by simpa using hf,by simpa using ht,fun A => ?_⟩
  have he := A.S.small.range.1
  obtain ⟨G,Q⟩ := (h₂' ε ⟨he,hε₂⟩ _ A.S.range A.J.D A.J.M).1
  have Q' := h₃ ε ⟨he,hε₃⟩ _ A.S.range A.J.D A.J.M
  rw [show 4*P.κ = 2*(2*P.κ) by ring] at Q'
  exact ⟨⟨G,Q⟩,⟨K₃,C₃,G₃,Q'⟩,h₁ ε ⟨he,hε₁⟩ _ A.S.range A.J.D A.J.M⟩

theorem Ready.gates {S : SourcePlan P} (R : S.Ready D ε) (H : A.Critical g m)
    (hK : values K = A.bulkInput g m n) :
    let a := totalCost P.L A.S.rg.h A.S.rg.t (2*P.κ) S.K₂ S.C₂ (D.center P.L ε) K 1
    a.1 ≤ ENNReal.ofReal (S.β/2) ∧ a.2 ≤ ENNReal.ofReal (S.β/2) := by
  intro a
  have hm := Dynamics.field_mono (A := A) (f := values K) (by linarith [P.κp] : P.κ ≤ 2*P.κ)
  have ht := H.double_rate R.small n hK K S.cp S.kp
  have hf := (H.rates R.small n hK K S.cp).1
  simp only [stepCost,lineSize,norm_zero,ENNReal.ofReal_zero,zero_mul,add_zero] at hf ht
  simp only [a,totalCost,norm_one,ENNReal.ofReal_one,one_mul]
  exact ⟨(add_le_add hm le_rfl).trans (hf.trans (ENNReal.ofReal_le_ofReal R.high)),
    ht.trans (ENNReal.ofReal_le_ofReal R.low)⟩

end SourcePlan
end
end ConformalPhi4.Volume
