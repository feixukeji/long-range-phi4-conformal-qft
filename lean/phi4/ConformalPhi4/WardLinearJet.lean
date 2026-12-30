import ConformalPhi4.WardAffineProject
import ConformalPhi4.WardProjectionTaylor

/-! Mixed jets of linear polynomials and their normalization at a positive radius. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Projection
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 700000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk} {h t κ d s : ℝ}
open Topology

variable {F : (Field σ hσ X) →L[ℝ] ℂ} {b : ℝ≥0∞}

/-- This form also applies to a direction seminorm with a kernel. -/
def LinearBudget (h : ℝ) (F : (Field σ hσ X) →L[ℝ] ℂ) (b : ℝ≥0∞) : Prop :=
  ∀ (v : (Field σ hσ X)) (u : ℝ), 0 < u → (directionNorm σ hσ X) v ≤ u →
    ENNReal.ofReal h * ENNReal.ofReal ‖F v‖ ≤ ENNReal.ofReal u * b

theorem linear_tail (F : (Field σ hσ X) →L[ℝ] ℂ) (x : (Field σ hσ X)) {i : ℕ} (hi : 2 ≤ i) :
    iteratedFDeriv ℝ i F x = 0 := by
  cases i with
  | zero => omega
  | succ j =>
    refine ContinuousMultilinearMap.ext fun v => ?_
    rw [iteratedFDeriv_succ_apply_right]
    simp only [ContinuousLinearMap.fderiv,iteratedFDeriv_const_of_ne (by omega : j ≠ 0)]
    rfl

theorem LinearBudget.first (H : LinearBudget h F b) (x : (Field σ hσ X)) :
    ENNReal.ofReal h * sharp (directionNorm σ hσ X) (iteratedFDeriv ℝ 1 F x) ≤ b := by
  rw [sharp,ENNReal.mul_iSup]
  refine iSup_le fun u => ?_
  rw [iteratedFDeriv_one_apply,ContinuousLinearMap.fderiv]
  simpa only [ENNReal.ofReal_one,one_mul] using H _ 1 one_pos (u 0).property

lemma sharp_zero_exact {f : (Field σ hσ X) → ℂ} (x : (Field σ hσ X)) :
    sharp (directionNorm σ hσ X) (iteratedFDeriv ℝ 0 f x) = ENNReal.ofReal ‖f x‖ := by
  apply le_antisymm
  · exact iSup_le (fun u => by simp)
  · simpa using sharp_eval_le (p := (directionNorm σ hσ X)) (iteratedFDeriv ℝ 0 f x)
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

theorem LinearBudget.jet (H : LinearBudget h F b) (x : (Field σ hσ X)) :
    fieldJet h F x ≤ ENNReal.ofReal ‖F x‖ + b := by
  unfold fieldJet activityJet
  rw [← sum_subset (range_mono (by decide : 2 ≤ 10)) (fun j _ hj => by
    rw [linear_tail F _ (le_of_not_gt (mt mem_range.mpr hj))]
    simp [sharp])]
  simpa [sum_range_succ,sharp_zero_exact] using
    add_le_add (le_refl (ENNReal.ofReal ‖F x‖)) (H.first x)

theorem LinearBudget.zero (H : LinearBudget h F b) : zeroFieldNorm h F ≤ b :=
  (H.jet 0).trans (by simp)

theorem LinearBudget.at_radius (H : LinearBudget h F b) (hh : 0 < h)
    {x : (Field σ hσ X)} {u : ℝ} (hu : 0 < u) (hx : (directionNorm σ hσ X) x ≤ u) :
    fieldJet h F x ≤ ENNReal.ofReal (u/h + 1)*b := by
  refine (H.jet x).trans ?_
  rw [ENNReal.ofReal_add (div_nonneg hu.le hh.le) zero_le_one,ENNReal.ofReal_one,add_mul,one_mul]
  refine add_le_add ?_ le_rfl
  rw [div_eq_inv_mul,ENNReal.ofReal_mul (inv_nonneg.mpr hh.le),
    ENNReal.ofReal_inv_of_pos hh,mul_assoc]
  rw [mul_comm (ENNReal.ofReal h)⁻¹,← div_eq_mul_inv,ENNReal.le_div_iff_mul_le
    (.inl (ENNReal.ofReal_pos.mpr hh).ne') (.inl ENNReal.ofReal_ne_top),mul_comm]
  exact H _ _ hu hx

theorem LinearBudget.regular (H : LinearBudget h F b) (hh : 0 < h) (hb : b ≠ ⊤) :
    Regular F := by
  have hs (x) := H.first x
  have hn (x) : sharp (directionNorm σ hσ X) (iteratedFDeriv ℝ 1 F x) ≠ ⊤ := by
    have h' := ne_top_of_le_ne_top hb (hs x)
    exact fun he => h' (by rw [he,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hh).ne'])
  have he (j) (hj : 1 ≤ j) (x y : (Field σ hσ X)) : iteratedFDeriv ℝ j F x = iteratedFDeriv ℝ j F y := by
    by_cases hu : j = 1
    · subst j
      exact ContinuousMultilinearMap.ext fun v => by simp [iteratedFDeriv_one_apply]
    rw [linear_tail F _ (by omega : 2 ≤ j),linear_tail F y (by omega : 2 ≤ j)]
  refine ⟨⟨F,F.contDiff,?_,?_⟩,rfl⟩
  · intro j _ x
    by_cases h₀ : j = 0
    · subst j; rw [sharp_zero_exact]; exact ENNReal.ofReal_ne_top
    by_cases h₁ : j = 1
    · subst j; exact hn x
    rw [linear_tail F x (by omega : 2 ≤ j)]; simp [sharp]
  intro j _ x
  by_cases h₀ : j = 0
  · subst j
    have hu : Tendsto (fun y => ENNReal.ofReal ‖F y - F x‖) (𝓝 x) (𝓝 0) := by
      have hc : Continuous (fun y => ENNReal.ofReal ‖F y - F x‖) := ENNReal.continuous_ofReal.comp (F.continuous.sub continuous_const).norm
      simpa using hc.tendsto x
    refine hu.congr fun y => ?_
    apply le_antisymm
    · simpa using sharp_eval_le (p := (directionNorm σ hσ X)) (iteratedFDeriv ℝ 0 F y - iteratedFDeriv ℝ 0 F x)
        (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    · exact iSup_le fun u => by simp
  simp only [fun y => he j (by omega) y x,sub_self]
  simpa [sharp] using (tendsto_const_nhds (x := (0:ℝ≥0∞)) (f := 𝓝 x))

lemma deriv_cost {f : (Field σ hσ X) → ℂ} (hf : zeroFieldNorm h f ≤ b) :
    LinearBudget h (fderiv ℝ f 0) b := by
  intro v u hu hv
  have hs := sharp_scale (directionNorm σ hσ X) (iteratedFDeriv ℝ 1 f 0) (r := fun _ => u)
    (fun _ => hu) (fun _ => v) (fun _ => hv)
  simp only [iteratedFDeriv_one_apply,prod_const,card_univ,Fintype.card_fin,pow_one] at hs
  have hj := single_le_sum (f := fun j => ENNReal.ofReal (h^j/j.factorial) *
    sharp (directionNorm σ hσ X) (iteratedFDeriv ℝ j f 0)) (fun _ _ => zero_le) (show 1 ∈ range 10 by decide)
  have h' := hj.trans hf
  simp only [pow_one,Nat.factorial_one,Nat.cast_one,div_one] at h'
  refine (mul_le_mul_of_nonneg_left hs zero_le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h' zero_le

end
end ConformalPhi4.BMS.Projection
