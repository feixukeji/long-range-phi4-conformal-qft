import ConformalPhi4.WardFrameLimit

/-! All three gaps at the width ε^(1/3), including the remainder exponents. -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff
noncomputable section
open BMS Tiling
set_option maxHeartbeats 1200000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {ε p K₂ C B : ℝ} {A : D.Dynamics P ε} {g m : ℝ}
open Dynamics Abstract
open scoped Topology
open BMS.Wick
local notation "ℓ" => (P.L:ℝ)

lemma tiny_eventually (P : Plan N) (j : Power) (K : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), K * ε ≤ ε^(1/3:ℝ) * (Wick.rate P.L ε j / 4) := by
  have hp := rate_pos P j 0
  have h₁ := eventually_power_le K (show 0 < Wick.rate P.L 0 j / 8 by positivity)
    (by norm_num : (1/3:ℝ) < 1)
  have h₂ : ∀ᶠ ε in 𝓝[>] (0:ℝ), Wick.rate P.L 0 j / 8 ≤ Wick.rate P.L ε j / 4 :=
    eventually_nhdsWithin_of_eventually_nhds
      ((((rate_continuous P j).div_const 4).tendsto 0).eventually_const_le (by linarith))
  filter_upwards [h₁,h₂,self_mem_nhdsWithin] with ε h h' he
  have he' : 0 < ε := he
  rw [Real.rpow_one,mul_comm (Wick.rate P.L 0 j / 8)] at h
  exact h.trans (mul_le_mul_of_nonneg_left h' (by positivity))

def Gaps (P : Plan N) (C B ε : ℝ) : Prop :=
  let a := Wick.rate P.L ε .linear
  let b := Wick.rate P.L ε .square
  let c := Wick.rate P.L ε .fourth
  let d := oddLoss P B ε
  let d' := evenLoss P B ε
  let h := columnPrice P C B .linear * ε
  let h' := Frame.evenHeight P C B * ε
  let θ := ε^(1/3:ℝ)
  Gap a d h θ ∧ Gap b (2*c) h' θ ∧ Gap c (d'+h') (2*h') θ ∧
    h+d ≤ oddRem P ε ∧ 2*h'+(d'+h') ≤ evenRem P

theorem gaps_eventually (hw : Wide P) (C B : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Gaps P C B ε := by
  let o := columnPrice P C B .linear
  let h := Frame.evenHeight P C B
  have ho : 0 < o := columnPrice_pos _ _ _ _
  have he : 0 < h := (columnPrice_pos P C B .square).trans_le (le_max_left _ _)
  filter_upwards [limiting_gaps hw B o h,tiny_eventually P .linear o,
    tiny_eventually P .square h,tiny_eventually P .fourth (2*h),self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds zero_lt_one)] with ε hu h₁ h₂ h₃ hε hε'
  have ha : 0 < ε := hε
  have hp := Real.rpow_pos_of_pos ha (1/3:ℝ)
  have hq := Real.rpow_le_one ha.le hε' (by norm_num : (0:ℝ) ≤ 1/3)
  have hb := rate_pos P .fourth ε
  obtain ⟨hd,hd'⟩ := loss_nn P B ha
  obtain ⟨hu₁,hu₂,hu₃,hu₄,hu₅⟩ := hu
  rw [mul_assoc] at h₃
  refine ⟨⟨rate_pos P .linear ε,hd,(mul_pos ho ha).le,hp,hq,h₁,?_⟩,
    ⟨rate_pos P .square ε,(mul_pos zero_lt_two hb).le,(mul_pos he ha).le,hp,hq,h₂,hu₅⟩,
    ⟨hb,add_nonneg hd' (mul_pos he ha).le,(mul_pos zero_lt_two (mul_pos he ha)).le,
      hp,hq,h₃,?_⟩,hu₁,hu₂⟩
  · exact (le_add_of_nonneg_left (mul_pos ho ha).le).trans (hu₁.trans hu₃)
  · exact (le_add_of_nonneg_left (mul_pos zero_lt_two (mul_pos he ha)).le).trans (hu₂.trans hu₄)

end
end ConformalPhi4.Flow.FC.DCutoff
