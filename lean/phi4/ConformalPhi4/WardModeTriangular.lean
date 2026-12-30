import ConformalPhi4.WardModeBudget

/-! Cost of changing a point polynomial to Wick order. At both radii
the triangular change does not lose a power of L. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Projection
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 700000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk} {h t κ d s : ℝ}
variable {f V : Field σ hσ X → ℂ} {b : ℝ≥0∞} {v k : ℝ}

def Mode.degree : Mode → ℕ
  | .scalar => 0
  | .linear => 1
  | .square => 2
  | .fourth => 4

def triangular (k : ℝ) : ℝ≥0∞ :=
  1 + ENNReal.ofReal k + ENNReal.ofReal (3*k^2) + ENNReal.ofReal (6*k)

lemma triangular_fin (k : ℝ) : triangular k ≠ ⊤ := by unfold triangular; finiteness

lemma add_cost (x y : ℂ) : ENNReal.ofReal ‖x+y‖ ≤ ENNReal.ofReal ‖x‖ + ENNReal.ofReal ‖y‖ :=
  (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans_eq
    (ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _))

lemma mul_cost {a b r : ℝ≥0∞} {x y : ℂ} (hx : ENNReal.ofReal ‖x‖ ≤ a)
    (hy : r * ENNReal.ofReal ‖y‖ ≤ b) : r * ENNReal.ofReal ‖x*y‖ ≤ a*b := by
  rw [norm_mul,ENNReal.ofReal_mul (norm_nonneg _),mul_left_comm]
  exact mul_le_mul hx hy zero_le zero_le

theorem Raw.convert (hb : Raw h f V b) (hh : 1 ≤ h) (hv : |v| ≤ k) (j : Mode) :
    ENNReal.ofReal (h^j.degree) * ENNReal.ofReal ‖j.localValue v f V‖ ≤ triangular k * b := by
  have hk := (abs_nonneg _).trans hv
  have ht : 1 ≤ triangular k := by
    unfold triangular; exact le_self_add.trans (le_self_add.trans le_self_add)
  have h₂ := hb.square
  have h₄ := hb.fourth
  have hm {n m : ℕ} (he : n ≤ m) : ENNReal.ofReal (h^n) ≤ ENNReal.ofReal (h^m) :=
    ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hh he)
  have h₄₂ := (mul_le_mul_of_nonneg_right (hm (by decide : 2 ≤ 4)) zero_le).trans h₄
  have hn : 1 ≤ ENNReal.ofReal (h^2) := ENNReal.one_le_ofReal.mpr (one_le_pow₀ hh)
  have h₂₀ := (mul_le_mul_of_nonneg_right hn zero_le).trans h₂
  have h₄₀ := (mul_le_mul_of_nonneg_right hn zero_le).trans h₄₂
  cases j with
  | linear =>
    rw [Mode.degree,pow_one]
    exact hb.linear.trans (le_mul_of_one_le_left zero_le ht)
  | fourth => exact h₄.trans (le_mul_of_one_le_left zero_le ht)
  | square =>
    have he : ENNReal.ofReal ‖6*(v:ℂ)‖ ≤ ENNReal.ofReal (6*k) := by
      apply ENNReal.ofReal_le_ofReal
      simpa [norm_mul] using (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 6))
    simp only [Mode.degree,Mode.localValue]
    refine (mul_le_mul_of_nonneg_left (add_cost _ _) zero_le).trans ?_
    rw [mul_add,triangular,add_mul]
    exact add_le_add (h₂.trans (le_mul_of_one_le_left zero_le (le_self_add.trans le_self_add)))
      (mul_cost he h₄₂)
  | scalar =>
    have hv₁ : ENNReal.ofReal ‖(v:ℂ)‖ ≤ ENNReal.ofReal k := by simpa using ENNReal.ofReal_le_ofReal hv
    have hv₂ : ENNReal.ofReal ‖3*(v:ℂ)^2‖ ≤ ENNReal.ofReal (3*k^2) := by
      apply ENNReal.ofReal_le_ofReal
      simpa [norm_mul,norm_pow] using (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) hv 2) (by norm_num : (0:ℝ) ≤ 3))
    simp only [Mode.degree,Mode.localValue,pow_zero,ENNReal.ofReal_one,one_mul]
    have hc := mul_cost hv₁ h₂₀
    have hd := mul_cost hv₂ h₄₀
    rw [one_mul] at hc hd
    rw [triangular,add_mul,add_mul,add_mul,one_mul]
    exact (add_cost _ _).trans ((add_le_add ((add_cost _ _).trans
      (add_le_add hb.scalar hc)) hd).trans le_self_add)

end
end ConformalPhi4.BMS.Projection
