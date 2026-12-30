import ConformalPhi4.WardFrameLarge

/-! Strict gaps at ε=0 and their stability on the right. -/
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

lemma rate_eq (P : Plan N) (j : Power) (ε : ℝ) :
    Wick.rate P.L ε j = (P.L:ℝ)^(-(j.degree:ℝ) * scalingDimension ε) := by
  rw [Wick.rate,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  congr 1; ring

lemma rate_pos (P : Plan N) (j : Power) (ε : ℝ) :
    0 < Wick.rate P.L ε j := by
  rw [rate_eq]
  exact Real.rpow_pos_of_pos (zero_lt_one.trans P.L1) _

def oddRem (P : Plan N) (ε : ℝ) := (P.L:ℝ)^(-3*scalingDimension ε+2*η)
def evenRem (P : Plan N) := (P.L:ℝ)^(-(7/2:ℝ)+2*η)

lemma loss_nn (P : Plan N) (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    0 ≤ oddLoss P B ε ∧ 0 ≤ evenLoss P B ε := by
  have h₁ := oddRate_pos P ε
  have h₂ := Dynamics.evenRate_pos P ε
  have ha := unitSwap_pos P
  have hb := swapPrice_pos P .linear
  have hc := swapPrice_pos P .square
  have hd := swapPrice_pos P .fourth
  unfold oddLoss evenLoss freePrice
  constructor <;> positivity

lemma rate_continuous (P : Plan N) (j : Power) : Continuous (fun ε => Wick.rate P.L ε j) := by
  simp_rw [rate_eq]
  have hL := zero_lt_one.trans P.L1
  unfold scalingDimension
  fun_prop (disch := first | positivity | exact hL.ne')

lemma limiting_gaps (hw : Wide P) (B Ho He : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ),
      Ho*ε + oddLoss P B ε ≤ oddRem P ε ∧
      2*(He*ε)+(evenLoss P B ε + He*ε) ≤ evenRem P ∧
      oddRem P ε ≤ Wick.rate P.L ε .linear / 8 ∧
      evenRem P ≤ Wick.rate P.L ε .fourth / 8 ∧
      2*Wick.rate P.L ε .fourth ≤ Wick.rate P.L ε .square / 8 := by
  have hL := zero_lt_one.trans P.L1
  have oddC : Continuous (fun ε => oddLoss P B ε) := by
    unfold oddLoss oddRate scalingDimension
    fun_prop (disch := first | positivity | exact hL.ne' | norm_num)
  have evenC : Continuous (fun ε => evenLoss P B ε) := by
    unfold evenLoss Dynamics.evenRate scalingDimension
    fun_prop (disch := first | positivity | exact hL.ne' | norm_num)
  have remC : Continuous (oddRem P) := by
    unfold oddRem scalingDimension
    fun_prop (disch := first | positivity | exact hL.ne')
  have H (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) (h : f 0 < g 0) :
      ∀ᶠ ε in 𝓝[>] (0:ℝ), f ε ≤ g ε :=
    eventually_nhdsWithin_of_eventually_nhds
      (((hf.tendsto 0).eventually_lt (hg.tendsto 0) h).mono (fun _ h => h.le))
  obtain ⟨_,h₁,h₂,h₃,h₄,h₅⟩ := hw
  have h₁' := H (fun ε => Ho*ε + oddLoss P B ε) (oddRem P)
    ((continuous_const.mul continuous_id).add oddC) remC (by
      simp only [oddLoss,oddRate,oddRem,scalingDimension,sub_zero,mul_zero,zero_add,
        Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0),add_zero,← mul_assoc]
      exact h₁)
  have h₂' := H (fun ε => 2*(He*ε)+(evenLoss P B ε + He*ε)) (fun _ => evenRem P)
    ((continuous_const.mul (continuous_const.mul continuous_id)).add
      (evenC.add (continuous_const.mul continuous_id))) continuous_const (by
        simp only [evenLoss,Dynamics.evenRate,evenRem,scalingDimension,sub_zero,mul_zero,
          zero_add,Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0),add_zero,← mul_assoc]
        exact h₂)
  have h₃' := H (oddRem P) (fun ε => Wick.rate P.L ε .linear / 8)
    remC ((rate_continuous P _).div_const _) (by
      simpa [oddRem,rate_eq,Power.degree,scalingDimension] using h₃)
  have h₄' := H (fun _ => evenRem P) (fun ε => Wick.rate P.L ε .fourth / 8)
    continuous_const ((rate_continuous P _).div_const _) (by
      simpa [evenRem,rate_eq,Power.degree,scalingDimension] using h₄)
  have h₅' := H (fun ε => 2*Wick.rate P.L ε .fourth) (fun ε => Wick.rate P.L ε .square / 8)
    (continuous_const.mul (rate_continuous P _)) ((rate_continuous P _).div_const _) (by
      simpa [rate_eq,Power.degree,scalingDimension] using h₅)
  exact h₁'.and (h₂'.and (h₃'.and (h₄'.and h₅')))

end
end ConformalPhi4.Flow.FC.DCutoff
