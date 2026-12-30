import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ENNReal.BigOperators

/-! B0 的 Fréchet 导数范数与沿线喷射的比较。 -/

open scoped ENNReal

namespace ConformalPhi4.BMS

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- 对分别落在方向单位球中的参数取上确界。 -/
noncomputable def sharp (p : Seminorm ℝ F) {j : ℕ}
    (D : F [×j]→L[ℝ] ℂ) : ℝ≥0∞ :=
  ⨆ f : Fin j → {u : F // p u ≤ 1}, ENNReal.ofReal ‖D (fun i => (f i).val)‖

/-- B0 的九阶逐场范数，允许无穷大。 -/
noncomputable def activityJet (p : Seminorm ℝ F) (h : ℝ) (K : F → ℂ) (φ : F) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range 10,
    ENNReal.ofReal (h ^ j / j.factorial) * sharp p (iteratedFDeriv ℝ j K φ)

lemma iteratedDeriv_affine {K : F → ℂ} (hK : ContDiff ℝ 9 K)
    (φ f : F) {j : ℕ} (hj : j ≤ 9) :
    iteratedDeriv j (fun t : ℝ => K (φ + t • f)) 0 =
      iteratedFDeriv ℝ j K φ (fun _ => f) := by
  let T := (ContinuousLinearMap.id ℝ ℝ).smulRight f
  have hT (t : ℝ) : T t = t • f := rfl
  have hshift : ContDiff ℝ 9 (fun x => K (φ + x)) :=
    hK.comp (contDiff_const.add contDiff_id)
  change iteratedDeriv j ((fun x => K (φ + x)) ∘ T) 0 = _
  rw [iteratedDeriv_eq_iteratedFDeriv, T.iteratedFDeriv_comp_right hshift 0 (by exact_mod_cast hj),
    T.map_zero, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rw [iteratedFDeriv_comp_add_left, add_zero]
  simp only [hT, one_smul]

/-- 九阶完整方向界控制半径 `h` 内的所有低阶对角喷射。 -/
theorem diagonalJet_le_activityJet (p : Seminorm ℝ F) {h : ℝ} (hh : 0 < h)
    {K : F → ℂ} (hK : ContDiff ℝ 9 K) (φ f : F) (hf : p f ≤ h)
    {n : ℕ} (hn : n ≤ 9) :
    ENNReal.ofReal (∑ j ∈ Finset.range (n + 1),
      ‖iteratedDeriv j (fun t : ℝ => K (φ + t • f)) 0‖ / j.factorial) ≤ activityJet p h K φ := by
  let u := h⁻¹ • f
  have hu : p u ≤ 1 := by
    dsimp [u]
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh), ← div_eq_inv_mul]
    exact (div_le_one hh).2 hf
  have hfu : f = h • u := by simp [u, smul_smul, hh.ne']
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  refine (Finset.sum_le_sum (fun j hj => ?_)).trans
    (Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega)))
  have hj9 : j ≤ 9 := by have := Finset.mem_range.mp hj; omega
  have hs : ENNReal.ofReal ‖iteratedFDeriv ℝ j K φ (fun _ => u)‖ ≤
      sharp p (iteratedFDeriv ℝ j K φ) :=
    le_iSup (fun v : Fin j → {u : F // p u ≤ 1} =>
      ENNReal.ofReal ‖iteratedFDeriv ℝ j K φ (fun i => (v i).val)‖) (fun _ => ⟨u, hu⟩)
  have heq : ‖iteratedDeriv j (fun t : ℝ => K (φ + t • f)) 0‖ =
      h ^ j * ‖iteratedFDeriv ℝ j K φ (fun _ => u)‖ := by
    rw [iteratedDeriv_affine hK φ f hj9]
    calc
      _ = ‖iteratedFDeriv ℝ j K φ (fun _ => h • u)‖ :=
        congrArg (fun v : F => ‖iteratedFDeriv ℝ j K φ (fun _ => v)‖) hfu
      _ = _ := by
        rw [ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hh.le _)]
  rw [heq, mul_div_right_comm, ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_of_nonneg_left hs zero_le

end ConformalPhi4.BMS
