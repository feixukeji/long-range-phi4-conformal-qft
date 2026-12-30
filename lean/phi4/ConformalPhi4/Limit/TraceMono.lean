import ConformalPhi4.Limit.TracePower

open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Classical
variable {X : Finset Blk} {σ : ℕ} {hσ : 2 ≤ σ} {h : ℝ}
local notation "V" => BMS.Field σ hσ X
local notation "p" => directionNorm σ hσ X

/-- 零、一次坐标导数和二次坐标导数都允许作为线性插入。 -/
def pointLinear (ht : TraceBound σ hσ X) (x : X) (a : ↥(mi 2)) (y : cube x.val.pos) :
    V →L[ℝ] ℂ :=
  let v : V →ₗ[ℝ] ℂ := {
    toFun := fun φ => (fieldTrace φ x a y.val : ℂ)
    map_add' := fun φ ψ => by rw [trace_sum _ _ _ _ y.property,Complex.ofReal_add]
    map_smul' := fun c φ => by rw [trace_scale _ _ _ _ y.property,Complex.ofReal_mul]; rfl }
  v.mkContinuous ht.choose (fun φ => by
    change ‖(fieldTrace φ x a y.val : ℂ)‖ ≤ _
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (trace_le_direction φ _ _ y.property).trans (ht.choose_spec.2 φ))

lemma pointLinear_bound (ht : TraceBound σ hσ X) (x : X) (a : ↥(mi 2)) (y : cube x.val.pos)
    (φ : V) : ‖pointLinear ht x a y φ‖ ≤ p φ := by
  change ‖(fieldTrace φ x a y.val : ℂ)‖ ≤ _
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact trace_le_direction _ _ _ y.property

lemma linear_jet (l : V →L[ℝ] ℂ) (hl : ∀ φ, ‖l φ‖ ≤ p φ)
    (hh : 0 ≤ h) (φ : V) : fieldJet h l φ ≤ ENNReal.ofReal (p φ + h) := by
  unfold fieldJet activityJet
  rw [← sum_subset (s₁ := ({0,1} : Finset ℕ)) (by decide : ({0,1} : Finset ℕ) ⊆ range 10)
    (fun j _ hn => ?_)]
  · simp only [sum_insert (show 0 ∉ ({1}:Finset ℕ) by decide),sum_singleton,
      pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,ENNReal.ofReal_one,one_mul,
      pow_one,Nat.factorial_one]
    rw [ENNReal.ofReal_add (apply_nonneg _ _) hh]
    refine add_le_add (iSup_le (fun v => ?_)) (mul_le_of_le_one_right zero_le (iSup_le fun v => ?_))
    · rw [iteratedFDeriv_zero_apply]; exact ENNReal.ofReal_le_ofReal (hl _)
    rw [iteratedFDeriv_one_apply,l.fderiv]
    exact ENNReal.ofReal_le_one.mpr ((hl _).trans (v 0).property)
  simp only [mem_insert,mem_singleton,not_or] at hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.1
  have hk : k ≠ 0 := by omega
  have he : iteratedFDeriv ℝ (k+1) l φ = 0 := by
    ext v
    rw [iteratedFDeriv_succ_apply_right]
    simp only [l.fderiv,iteratedFDeriv_const_of_ne hk]; rfl
  simp [he,sharp]

lemma power_jet (l : V →L[ℝ] ℂ) (hl : ∀ φ, ‖l φ‖ ≤ p φ) (hh : 0 ≤ h) (j : ℕ) :
    Regular (fun φ => l φ ^ j) ∧
    ∀ φ, fieldJet h (fun ψ => l ψ ^ j) φ ≤ ENNReal.ofReal ((p φ + h)^j) := by
  have hr : Regular (fun φ => l φ) := Regular.of_comp (f := id) l hl contDiff_id
  induction j with
  | zero =>
    simp only [pow_zero]
    exact ⟨Regular.const _,fun φ => (fieldJet_const_le φ h 1).trans_eq (by rw [norm_one])⟩
  | succ j ih =>
    simp only [pow_succ]
    refine ⟨ih.1.mul hr,fun φ => (fieldJet_mul_le ih.1 hr hh φ).trans ?_⟩
    rw [ENNReal.ofReal_mul (pow_nonneg (add_nonneg (apply_nonneg _ _) hh) _)]
    exact mul_le_mul (ih.2 _) (linear_jet l hl hh _) zero_le zero_le

lemma monomial_jet (l u : V →L[ℝ] ℂ) (hl : ∀ φ, ‖l φ‖ ≤ p φ) (hu : ∀ φ, ‖u φ‖ ≤ p φ)
    (hh : 0 ≤ h) (j k : ℕ) :
    Regular (fun φ => l φ ^ j * u φ ^ k) ∧
    ∀ φ, fieldJet h (fun ψ => l ψ ^ j * u ψ ^ k) φ ≤ ENNReal.ofReal ((p φ + h)^(j+k)) := by
  obtain ⟨hr,h₁⟩ := power_jet l hl hh j
  obtain ⟨hs,h₂⟩ := power_jet u hu hh k
  refine ⟨hr.mul hs,fun φ => (fieldJet_mul_le hr hs hh φ).trans ?_⟩
  rw [pow_add,ENNReal.ofReal_mul (pow_nonneg (add_nonneg (apply_nonneg _ _) hh) _)]
  exact mul_le_mul (h₁ _) (h₂ _) zero_le zero_le

end
end ConformalPhi4.Limit
