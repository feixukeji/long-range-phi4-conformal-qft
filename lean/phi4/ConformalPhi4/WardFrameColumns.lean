import ConformalPhi4.WardFrameMaps

/-! The two central operator families satisfy the local column
inequalities of §5 on actual mixed-norm spaces. -/
open MeasureTheory Finset Filter
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 4500000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp
namespace Frame
variable (F : Frame A g m C B)
local notation "OddZ" => A.Center (-1)
local notation "EvenZ" => A.Center 1
local notation "U" => A.V Δ₀

def evenHeight (P : Plan N) (C B : ℝ) :=
  max (columnPrice P C B .square) (columnPrice P C B .fourth)

theorem odd_columns :
    letI := A.centerAdd (-1)
    letI := A.centerScalar (-1)
    Abstract.OddColumns F.odd (Wick.rate P.L ε .linear) (oddLoss P B ε)
      (columnPrice P C B .linear * ε) := by
  let := A.centerAdd (-1)
  let := A.centerScalar (-1)
  constructor
  · intro k
    obtain ⟨ha,hb⟩ := F.odd_apply k (1,0)
    simp only [mul_one,Submodule.coe_zero,map_zero,add_zero] at ha
    refine ⟨ha,?_⟩
    change ‖(F.odd k (1,0)).2‖ ≤ _
    rw [center_norm,hb,ha,readOdd_apply]
    simp only [one_smul,Submodule.coe_zero,add_zero]
    exact F.critical.vector_step F.ready (F.step k) (F.vector k .linear) (F.vector (k+1) .linear)
  · intro k z
    obtain ⟨ha,hb⟩ := F.odd_apply k (0,z)
    simp only [mul_zero,zero_add] at ha
    rw [center_norm z,center_norm,hb,ha,readOdd_apply,← Real.norm_eq_abs]
    simp only [zero_smul,zero_add]
    exact ⟨F.critical.amplitude_bound z.property F.small F.coeff k .linear,
      F.critical.projected_one F.ready F.small F.large (F.step k) F.coeff z.property
        (F.vector (k+1) .linear)⟩

lemma project_apply (z : ℝ × ℝ × EvenZ) : F.project z = z.2.2.val := by
  simp [project]

lemma unitCoeff_apply (k : ℕ) (z : ℝ × ℝ × EvenZ) :
    F.unitCoeff k z = A.realCoordinate g m k .scalar z.2.2.val := by
  rw [unitCoeff,LinearMap.comp_apply,project_apply]

theorem even_columns :
    letI := A.centerAdd 1
    letI := A.centerScalar 1
    Abstract.EvenColumns F.even (Wick.rate P.L ε .square) (Wick.rate P.L ε .fourth)
      (evenLoss P B ε) (evenHeight P C B * ε) := by
  let := A.centerAdd 1
  let := A.centerScalar 1
  constructor
  · intro k
    obtain ⟨ha,hb,he⟩ := F.even_apply k (1,0,0)
    simp only [mul_one,mul_zero,Submodule.coe_zero,map_zero,add_zero] at ha hb
    refine ⟨ha,hb,?_⟩
    rw [center_norm,he,ha,hb,unitCoeff_apply,readEven_apply]
    simp only [one_smul,zero_smul,Submodule.coe_zero,map_zero,add_zero,zero_add]
    exact (F.critical.vector_step F.ready (F.step k) (F.vector k .square) (F.vector (k+1) .square)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) A.S.small.range.1.le)
  · intro k
    obtain ⟨ha,hb,he⟩ := F.even_apply k (0,1,0)
    simp only [mul_one,mul_zero,Submodule.coe_zero,map_zero,add_zero] at ha hb
    refine ⟨ha,hb,?_⟩
    rw [center_norm,he,ha,hb,unitCoeff_apply,readEven_apply]
    simp only [one_smul,zero_smul,Submodule.coe_zero,map_zero,add_zero,zero_add]
    exact (F.critical.vector_step F.ready (F.step k) (F.vector k .fourth) (F.vector (k+1) .fourth)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) A.S.small.range.1.le)
  · intro k z
    obtain ⟨ha,hb,he⟩ := F.even_apply k (0,0,z)
    simp only [mul_zero,zero_add] at ha hb
    rw [center_norm z,center_norm,he,ha,hb,unitCoeff_apply,readEven_apply,
      ← Real.norm_eq_abs,← Real.norm_eq_abs]
    simp only [zero_smul,zero_add]
    exact ⟨F.critical.amplitude_bound z.property F.small F.coeff k .square,
      F.critical.amplitude_bound z.property F.small F.coeff k .fourth,
      F.critical.projected_two F.ready F.small F.large (F.step k) F.coeff F.units z.property
        (F.exact_unit _) (F.vector (k+1) .square) (F.vector (k+1) .fourth)⟩

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
