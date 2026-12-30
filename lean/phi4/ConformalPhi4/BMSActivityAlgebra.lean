import ConformalPhi4.BMSActivity

/-! Linear operations and extended norms for B0 activities. -/

open Finset Filter Topology
open scoped ENNReal

namespace ConformalPhi4.BMS

private theorem sharp_add_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Seminorm ℝ E) {j : ℕ} (D F : E [×j]→L[ℝ] ℂ) :
    sharp p (D + F) ≤ sharp p D + sharp p F := by
  apply iSup_le
  intro u
  let f (i : Fin j) := (u i).val
  change ENNReal.ofReal ‖(D + F) f‖ ≤ _
  rw [ContinuousMultilinearMap.add_apply]
  exact ((ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans_eq
    (ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _))).trans
      (add_le_add (le_iSup (fun v => ENNReal.ofReal ‖D fun i => (v i).val‖) u)
        (le_iSup (fun v => ENNReal.ofReal ‖F fun i => (v i).val‖) u))

variable {𝕂 : Type*} [NontriviallyNormedField 𝕂] [NormedSpace 𝕂 ℂ] [SMulCommClass ℝ 𝕂 ℂ]

private theorem sharp_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Seminorm ℝ E) {j : ℕ} (D : E [×j]→L[ℝ] ℂ) (a : 𝕂) :
    sharp p (a • D) ≤ ENNReal.ofReal ‖a‖ * sharp p D := by
  apply iSup_le
  intro u
  let f (i : Fin j) := (u i).val
  change ENNReal.ofReal ‖(a • D) f‖ ≤ _
  rw [ContinuousMultilinearMap.smul_apply, norm_smul, ENNReal.ofReal_mul (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left (le_iSup (fun v => ENNReal.ofReal ‖D fun i => (v i).val‖) u) zero_le

variable {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Tiling.Blk}

private theorem jet_add (A B : Activity σ hσ X) {j : ℕ} (hj : j ≤ 9) (φ : Field σ hσ X) :
    iteratedFDeriv ℝ j (fun ψ => A ψ + B ψ) φ =
      iteratedFDeriv ℝ j A φ + iteratedFDeriv ℝ j B φ :=
  fun_iteratedFDeriv_add_apply ((A.smooth.of_le (by exact_mod_cast hj)).contDiffAt)
    ((B.smooth.of_le (by exact_mod_cast hj)).contDiffAt)

private theorem jet_smul (A : Activity σ hσ X) (a : 𝕂) {j : ℕ} (hj : j ≤ 9) (φ : Field σ hσ X) :
    iteratedFDeriv ℝ j (fun ψ => a • A ψ) φ = a • iteratedFDeriv ℝ j A φ :=
  iteratedFDeriv_const_smul_apply' ((A.smooth.of_le (by exact_mod_cast hj)).contDiffAt)

/-- The sum of two B0 activities is again an activity. -/
noncomputable def Activity.add (A B : Activity σ hσ X) : Activity σ hσ X where
  toFun := fun ψ => A ψ + B ψ
  smooth := A.smooth.add B.smooth
  finiteSharp j hj φ := by
    rw [jet_add A B hj]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨A.finiteSharp j hj φ, B.finiteSharp j hj φ⟩)
      (sharp_add_le _ _ _)
  continuousSharp j hj φ := by
    let p := directionNorm σ hσ X
    have h := (A.continuousSharp j hj φ).add (B.continuousSharp j hj φ)
    rw [add_zero] at h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    intro ψ
    simp only [jet_add A B hj]
    rw [show iteratedFDeriv ℝ j A ψ + iteratedFDeriv ℝ j B ψ -
        (iteratedFDeriv ℝ j A φ + iteratedFDeriv ℝ j B φ) =
      (iteratedFDeriv ℝ j A ψ - iteratedFDeriv ℝ j A φ) +
        (iteratedFDeriv ℝ j B ψ - iteratedFDeriv ℝ j B φ) by abel]
    exact sharp_add_le p _ _

/-- Scalar multiplication of a B0 activity. -/
noncomputable def Activity.smul (a : 𝕂) (A : Activity σ hσ X) : Activity σ hσ X where
  toFun := fun ψ => a • A ψ
  smooth := A.smooth.const_smul a
  finiteSharp j hj φ := by
    rw [jet_smul A a hj]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (A.finiteSharp j hj φ))
      (sharp_smul_le _ _ _)
  continuousSharp j hj φ := by
    let p := directionNorm σ hσ X
    have h := ENNReal.Tendsto.const_mul (A.continuousSharp j hj φ)
      (Or.inr (ENNReal.ofReal_ne_top (r := ‖a‖)))
    simp only [mul_zero] at h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    intro ψ
    simp only [jet_smul A a hj, ← smul_sub]
    exact sharp_smul_le p _ _

theorem fieldJet_add_le (A B : Activity σ hσ X) (h : ℝ) (φ : Field σ hσ X) :
    fieldJet h (A.add B) φ ≤ fieldJet h A φ + fieldJet h B φ := by
  unfold fieldJet activityJet
  rw [← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have hj' : j ≤ 9 := by have hj'' := mem_range.1 hj; omega
  change _ * sharp _ (iteratedFDeriv ℝ j (fun ψ => A ψ + B ψ) φ) ≤ _
  rw [jet_add A B hj', ← mul_add]
  exact mul_le_mul_of_nonneg_left (sharp_add_le _ _ _) zero_le

theorem fieldJet_smul_le (a : 𝕂) (A : Activity σ hσ X) (h : ℝ) (φ : Field σ hσ X) :
    fieldJet h (A.smul a) φ ≤ ENNReal.ofReal ‖a‖ * fieldJet h A φ := by
  unfold fieldJet activityJet
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hj' : j ≤ 9 := by have hj'' := mem_range.1 hj; omega
  change _ * sharp _ (iteratedFDeriv ℝ j (fun ψ => a • A ψ) φ) ≤ _
  rw [jet_smul A a hj', mul_left_comm (ENNReal.ofReal ‖a‖)]
  exact mul_le_mul_of_nonneg_left (sharp_smul_le _ _ _) zero_le

set_option maxHeartbeats 650000 in
theorem fieldNorm_add_le (h κ : ℝ) (A B : Activity σ hσ X) :
    fieldNorm h κ (A.add B) ≤ fieldNorm h κ A + fieldNorm h κ B := by
  refine iSup_le fun φ => ?_
  unfold fieldNorm
  simp only [div_eq_mul_inv] at ⊢
  refine (mul_le_mul_of_nonneg_right (fieldJet_add_le A B h φ) zero_le).trans ?_
  rw [add_mul]
  exact add_le_add (le_iSup (fun ψ => fieldJet h A ψ * _) φ) (le_iSup (fun ψ => fieldJet h B ψ * _) φ)

set_option maxHeartbeats 650000 in
theorem fieldNorm_smul_le (h κ : ℝ) (a : 𝕂) (A : Activity σ hσ X) :
    fieldNorm h κ (A.smul a) ≤ ENNReal.ofReal ‖a‖ * fieldNorm h κ A := by
  refine iSup_le fun φ => ?_
  unfold fieldNorm
  simp only [div_eq_mul_inv] at ⊢
  refine (mul_le_mul_of_nonneg_right (fieldJet_smul_le a A h φ) zero_le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_iSup (fun ψ => fieldJet h A ψ * _) φ) zero_le

end ConformalPhi4.BMS
