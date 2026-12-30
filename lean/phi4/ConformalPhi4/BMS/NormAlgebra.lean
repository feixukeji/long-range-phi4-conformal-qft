import ConformalPhi4.BMS.FluctuationProduct
import ConformalPhi4.BMS.SchwarzJet

/-! 合并任意阶场范数和零场范数的三角不等式与数乘估计。 -/
open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Order
open Flow Flow.FC Tiling Classical
noncomputable section
set_option maxHeartbeats 900000
variable {n σ L : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} {h κ : ℝ}
  {F H : RemainderData σ hσ}

def Smooth (n L : ℕ) (F : RemainderData σ hσ) :=
  ∀ X, IsPoly L 1 X → ContDiff ℝ n (F X)

lemma Smooth.add (hf : Smooth n L F) (hg : Smooth n L H) : Smooth n L (F+H) :=
  fun X hx => (hf X hx).add (hg X hx)

lemma Smooth.sub (hf : Smooth n L F) (hg : Smooth n L H) : Smooth n L (F-H) :=
  fun X hx => (hf X hx).sub (hg X hx)

lemma Smooth.mul (hf : Smooth n L F) (z : ℂ) : Smooth n L (z • F) :=
  fun X hx => (hf X hx).const_smul z

def normAt (star : Bool) (n L : ℕ) (h κ : ℝ) (F : RemainderData σ hσ) :=
  if star then globalZeroNorm n L 1 0 h F else globalFieldNorm n L 1 0 h κ F

private lemma jet_pm {f g : Field σ hσ X → ℂ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g)
    (φ : Field σ hσ X) :
    fieldJet n h (f+g) φ ≤ fieldJet n h f φ + fieldJet n h g φ ∧
    fieldJet n h (f-g) φ ≤ fieldJet n h f φ + fieldJet n h g φ := by
  unfold fieldJet
  rw [← sum_add_distrib]
  constructor
  all_goals
    refine sum_le_sum fun j hj => ?_
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    have h₁ := (hf.of_le (by exact_mod_cast hj' : (j:WithTop ℕ∞) ≤ n)).contDiffAt (x := φ)
    have h₂ := (hg.of_le (by exact_mod_cast hj' : (j:WithTop ℕ∞) ≤ n)).contDiffAt (x := φ)
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ zero_le
    refine iSup_le fun u => ?_
    let v := fun i => (u i).val
    have hv (i) : directionNorm σ hσ X (v i) ≤ 1 := (u i).property
    refine le_trans ?_ (add_le_add (sharp_eval_le _ v hv) (sharp_eval_le _ v hv))
    rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
  · rw [iteratedFDeriv_add_apply h₁ h₂]
    exact norm_add_le _ _
  · rw [iteratedFDeriv_sub_apply h₁ h₂]
    exact norm_sub_le _ _

private lemma norm_pair (star : Bool) {J : RemainderData σ hσ}
    (hj : ∀ X, IsPoly L 1 X → ∀ φ, fieldJet n h (J X) φ ≤
      fieldJet n h (F X) φ + fieldJet n h (H X) φ) :
    normAt star n L h κ J ≤ normAt star n L h κ F + normAt star n L h κ H := by
  cases star
  · refine le_trans ?_ (polymerNorm_add_le L 1 0 (fun X => fieldNorm n h κ (F X))
      (fun X => fieldNorm n h κ (H X)))
    refine polymerNorm_mono_poly (u := fun X => fieldNorm n h κ (J X)) fun X hx => ?_
    refine iSup_le fun φ => ?_
    rw [div_eq_mul_inv]
    refine (mul_le_mul_of_nonneg_right (hj X hx φ) zero_le).trans ?_
    rw [add_mul,← div_eq_mul_inv,← div_eq_mul_inv]
    exact add_le_add (le_iSup (fun ψ => fieldJet n h (F X) ψ / ENNReal.ofReal (largeReg κ ψ)) φ)
      (le_iSup (fun ψ => fieldJet n h (H X) ψ / ENNReal.ofReal (largeReg κ ψ)) φ)
  · refine le_trans ?_ (polymerNorm_add_le L 1 0 (fun X => zeroFieldNorm n h (F X))
      (fun X => zeroFieldNorm n h (H X)))
    exact polymerNorm_mono_poly fun X hx => hj X hx 0

lemma normAt_add (star : Bool) (hf : Smooth n L F) (hg : Smooth n L H) :
    normAt star n L h κ (F+H) ≤ normAt star n L h κ F + normAt star n L h κ H :=
  norm_pair star fun X hx φ => (jet_pm (hf X hx) (hg X hx) φ).1

lemma normAt_sub (star : Bool) (hf : Smooth n L F) (hg : Smooth n L H) :
    normAt star n L h κ (F-H) ≤ normAt star n L h κ F + normAt star n L h κ H :=
  norm_pair star fun X hx φ => (jet_pm (hf X hx) (hg X hx) φ).2

lemma normAt_mul (star : Bool) (hh : 0 < h) (hf : Smooth n L F) (z : ℂ) :
    normAt star n L h κ (z • F) ≤ ENNReal.ofReal ‖z‖ * normAt star n L h κ F := by
  have hj (X) (hx : IsPoly L 1 X) (φ : Field σ hσ X) :
      fieldJet n h ((z • F) X) φ ≤ ENNReal.ofReal ‖z‖ * fieldJet n h (F X) φ :=
    (Fluct.jet_mul hh.le (contDiff_const (c := z)) (hf X hx) φ).trans
      (mul_le_mul_of_nonneg_right (Fluct.jet_const n φ h z) zero_le)
  cases star
  · change globalFieldNorm _ _ _ _ _ _ _ ≤ _ * globalFieldNorm _ _ _ _ _ _ _
    unfold globalFieldNorm
    rw [← polymerNorm_mul]
    refine polymerNorm_mono_poly fun X hx => iSup_le fun φ => ?_
    rw [div_eq_mul_inv]
    refine (mul_le_mul_of_nonneg_right (hj X hx φ) zero_le).trans ?_
    rw [mul_assoc,← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (le_iSup
      (fun ψ => fieldJet n h (F X) ψ / ENNReal.ofReal (largeReg κ ψ)) φ) zero_le
  · change globalZeroNorm _ _ _ _ _ _ ≤ _ * globalZeroNorm _ _ _ _ _ _
    unfold globalZeroNorm
    rw [← polymerNorm_mul]
    exact polymerNorm_mono_poly fun X hx => hj X hx 0

end
end ConformalPhi4.BMS.Order
