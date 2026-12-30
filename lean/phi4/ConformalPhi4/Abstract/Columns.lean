import ConformalPhi4.Abstract.Projection
import ConformalPhi4.Abstract.Even
open MeasureTheory Filter Topology
open scoped SchwartzMap RealInnerProductSpace
noncomputable section
namespace ConformalPhi4.Abstract
set_option maxHeartbeats 800000

open Dichotomy

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {a b d h ε D : ℝ}

/-- Realizing a possibly redundant coordinate system modulo the unit. X is
the physical mark, Y the coordinates. No inverse to the chart is needed. -/
structure Chart (layer : ℕ → Layer X) (free : ℕ → Module.End ℝ X)
    (T : ℕ → Module.End ℝ Y) (ε D : ℝ) where
  read : ℕ → Y →ₗ[ℝ] X
  scalar : ℕ → Y →ₗ[ℝ] ℝ
  realize : ∀ i v, free i (read i v) -
    (scalar i v • (layer (i+1)).unit + read (i+1) (T i v)) ∈ (layer (i+1)).null
  cost : ∀ i v, (layer i).mix ε (read i v) ≤ D * ‖v‖

lemma Chart.large {layer : ℕ → Layer X} {free : ℕ → Module.End ℝ X}
    {T : ℕ → Module.End ℝ Y} (u : Chart layer free T ε D) (he : 0 < ε)
    (i : ℕ) (x : Y) : ‖u.read i x‖ ≤ (D/ε^2) * ‖x‖ := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  exact (le_max_right _ _).trans (u.cost i x)

/-- W₁ and a projected odd remainder. Here h includes the constant used to
rescale the remainder norm. The location may move under blocking. -/
structure OddColumns (T : ℕ → Module.End ℝ (ℝ × Z)) (a d h : ℝ) : Prop where
  wick : ∀ i, (T i (e Z)).1 = a ∧ ‖(T i (e Z)).2‖ ≤ h
  projected : ∀ i z, |(T i (0,z)).1| ≤ a/8 * ‖z‖ ∧ ‖(T i (0,z)).2‖ ≤ d * ‖z‖

theorem OddColumns.step {T : ℕ → Module.End ℝ (ℝ × Z)} (u : OddColumns T a d h) :
    OneStep T a d h := by
  have eq (i : ℕ) (v : ℝ × Z) :
      T i v = v.1 • T i (e Z) + T i (0,v.2) := by
    rw [← map_smul,← map_add]; simp [e]
  constructor
  · intro i v
    rw [eq,Prod.fst_add,Prod.smul_fst,(u.wick i).1,smul_eq_mul,
      mul_comm v.1,add_sub_cancel_left]
    exact (u.projected i v.2).1
  · intro i v
    rw [eq,Prod.snd_add,Prod.smul_snd]
    refine (norm_add_le _ _).trans (add_le_add ?_ (u.projected i v.2).2)
    rw [norm_smul,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right (u.wick i).2 (abs_nonneg _)

/-- The Wick columns are computed before applying the projection to a general
remainder. Their errors stay in the last coordinate. -/
structure EvenColumns (T : ℕ → Module.End ℝ (ℝ × ℝ × Z)) (a b d h : ℝ) : Prop where
  wick₂ : ∀ i, (T i (1,0,0)).1 = a ∧ (T i (1,0,0)).2.1 = 0 ∧ ‖(T i (1,0,0)).2.2‖ ≤ h
  wick₄ : ∀ i, (T i (0,1,0)).1 = 0 ∧ (T i (0,1,0)).2.1 = b ∧ ‖(T i (0,1,0)).2.2‖ ≤ h
  projected : ∀ i z, |(T i (0,0,z)).1| ≤ a/8 * ‖z‖ ∧ |(T i (0,0,z)).2.1| ≤ b/8 * ‖z‖ ∧
    ‖(T i (0,0,z)).2.2‖ ≤ d * ‖z‖

theorem EvenColumns.step {T : ℕ → Module.End ℝ (ℝ × ℝ × Z)} (u : EvenColumns T a b d h) :
    TwoStep T a b d h := by
  have eq (i : ℕ) (v : ℝ × ℝ × Z) :
      T i v = v.1 • T i (1,0,0) + v.2.1 • T i (0,1,0) + T i (0,0,v.2.2) := by
    rw [← map_smul,← map_smul,← map_add,← map_add]
    congr 1
    ext <;> simp
  constructor
  · intro i v
    rw [eq,Prod.fst_add,Prod.fst_add,Prod.smul_fst,Prod.smul_fst,
      (u.wick₂ i).1,(u.wick₄ i).1,smul_zero,add_zero,smul_eq_mul,mul_comm v.1,add_sub_cancel_left]
    exact (u.projected i v.2.2).1
  · intro i v
    rw [eq]
    simp only [Prod.snd_add,Prod.fst_add,Prod.smul_snd,Prod.smul_fst,
      (u.wick₂ i).2.1,(u.wick₄ i).2.1,mul_zero,zero_add,smul_eq_mul,
      mul_comm v.2.1 b,add_sub_cancel_left]
    exact (u.projected i v.2.2).2.1
  · intro i v
    rw [eq]
    simp only [Prod.snd_add,Prod.smul_snd,mul_add]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_)
      (u.projected i v.2.2).2.2)
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_comm h,mul_comm h]
    exact add_le_add (mul_le_mul_of_nonneg_left (u.wick₂ i).2.2 (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (u.wick₄ i).2.2 (abs_nonneg _))
end ConformalPhi4.Abstract
