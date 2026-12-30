import ConformalPhi4.WardPointResolved

/-! Simultaneous margin in the fourth row, with leading constant
chosen before the block size and the changed weight charged afterwards. -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff
noncomputable section
open BMS Tiling
set_option maxHeartbeats 1600000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {ε K K₂ J C B : ℝ} {A : D.Dynamics P ε} {g m : ℝ}
open Volume Dynamics
open Abstract Wick

def PointWide (P : Plan N) := 8 * movingPrice P ≤ (P.L:ℝ)^5

def pointRem (P : Plan N) (ε : ℝ) :=
  (P.L:ℝ)^(-(scalingDimension ε + 1) + 2*Abstract.η)

def PointGap (P : Plan N) (C B ε : ℝ) :=
  Abstract.Gap (Wick.rate P.L ε .linear) (pointLoss P B ε)
    (columnPrice P C B .linear * ε) (ε^(1/3:ℝ)) ∧
  columnPrice P C B .linear * ε + pointLoss P B ε ≤ pointRem P ε

lemma wide_point_eventually (K : ℝ) (N : NoiseBasis ρ) :
    ∀ᶠ L : ℕ in atTop, ∀ P : Plan N, P.L = L → P.K₀ = K → PointWide P := by
  filter_upwards [less_power (8*(1+Projection.linearPrice.toReal*(1+2*K))) 0 5
    (by norm_num)] with L h P hL hK
  unfold PointWide movingPrice
  rw [hL,hK]
  rw [Real.rpow_zero,mul_one,show (L:ℝ)^(5:ℝ) = (L:ℝ)^5 by norm_cast] at h
  exact h.le

lemma point_separation (P : Plan N) (ε : ℝ) :
    pointRem P ε ≤ Wick.rate P.L ε .linear / 8 := by
  have hL := zero_lt_one.trans P.L1
  have h : (P.L:ℝ)^((1:ℝ)/2) ≥ 8 := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le ((by norm_num : (8:ℝ)^2 ≤ 65536).trans P.large)
  have h₁ : (P.L:ℝ)^(-1+2*η) ≤ (8:ℝ)⁻¹ := by
    rw [← show -(-1+2*η) * (-1) = -1+2*η by ring,mul_neg_one,Real.rpow_neg hL.le]
    exact inv_anti₀ (by norm_num) (h.trans (Real.rpow_le_rpow_of_exponent_le P.L1.le
      (by norm_num [η])))
  rw [pointRem,show -(scalingDimension ε + 1)+2*η =
    -scalingDimension ε + (-1+2*η) by ring,Real.rpow_add hL,Wick.rate,Power.degree,pow_one,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left h₁ (by positivity)

theorem point_gap_eventually (hw : Wide P) (C B : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), PointGap P C B ε := by
  have hL := zero_lt_one.trans P.L1
  let h := columnPrice P C B .linear
  have hp : 0 < h := columnPrice_pos _ _ _ _
  have h₁ : Continuous (fun ε => h*ε + pointLoss P B ε) := by
    unfold pointLoss pointRate scalingDimension
    fun_prop (disch := first | positivity | exact hL.ne' | norm_num)
  have h₂ : Continuous (fun ε => pointRem P ε) := by
    unfold pointRem scalingDimension
    fun_prop (disch := first | positivity | exact hL.ne' | norm_num)
  have h₀ : h*0 + pointLoss P B 0 < pointRem P 0 := by
    have he := hw.2.1
    change 2*oddPrice P.c P.G P.K₀ * (P.L:ℝ)^(-(3*(3/4:ℝ))) <
      (P.L:ℝ)^(-3*(3/4:ℝ)+2*η) at he
    have h₃ := mul_lt_mul_of_pos_right he (Real.rpow_pos_of_pos hL (1/2:ℝ))
    rw [mul_assoc,← Real.rpow_add hL,← Real.rpow_add hL] at h₃
    rw [mul_zero,zero_add,pointLoss,pointRate,Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0),
      mul_zero,add_zero,← mul_assoc,pointRem]
    rw [show -(3*(3/4:ℝ)) + 1/2 = -(scalingDimension 0 + 1) by unfold scalingDimension; ring,
      show -3*(3/4:ℝ)+2*η+1/2 = -(scalingDimension 0 + 1)+2*η by unfold scalingDimension; ring] at h₃
    exact h₃
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    ((h₁.tendsto 0).eventually_lt (h₂.tendsto 0) h₀),tiny_eventually P .linear h,
    self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds zero_lt_one)] with ε he hh he' he''
  have hε : 0 < ε := he'
  have hd : 0 ≤ pointLoss P B ε := by
    have := pointCost_pos P
    have := pointRate_pos P ε
    unfold pointLoss freePrice; positivity
  have hl := (le_add_of_nonneg_left (mul_pos hp hε).le).trans (he.le.trans (point_separation P ε))
  exact ⟨⟨rate_pos P .linear ε,hd,(mul_pos hp hε).le,by positivity,
    Real.rpow_le_one hε.le he'' (by norm_num),hh,hl⟩,he.le⟩

end
end ConformalPhi4.Flow.FC.DCutoff
