import ConformalQFT.SpinUniquenessCorrelation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Angular contraction of two replicas. A uniform angular integration
gives the pairing recursion without introducing any Gaussian limit. -/

namespace ConformalQFT.Lattice.Uniqueness.Tangle
open MeasureTheory Set Filter Topology
noncomputable section
set_option maxHeartbeats 1000000

abbrev Bit := ZMod 2
abbrev Plane := Bit → ℝ

lemma bit_cases (a : Bit) : a = 0 ∨ a = 1 := by
  revert a
  decide

lemma bit_twice (a : Bit) : a+a = 0 := by
  revert a
  decide

def radiusSq (v : Plane) := v 0 ^ 2 + v 1 ^ 2

lemma radiusSq_nn (v : Plane) : 0 ≤ radiusSq v := add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Reflection through the line at angle `t/2`. -/
def turn (t : ℝ) : Plane →ₗ[ℝ] Plane where
  toFun v a := if a = 0 then v 0 * Real.cos t + v 1 * Real.sin t
    else v 0 * Real.sin t - v 1 * Real.cos t
  map_add' x y := by ext a; by_cases h : a = 0 <;> simp [h] <;> ring
  map_smul' c x := by ext a; by_cases h : a = 0 <;> simp [h] <;> ring

@[simp] lemma turn_zero (v : Plane) (t : ℝ) :
    turn t v 0 = v 0 * Real.cos t + v 1 * Real.sin t := by simp [turn]

@[simp] lemma turn_one (v : Plane) (t : ℝ) :
    turn t v 1 = v 0 * Real.sin t - v 1 * Real.cos t := by simp [turn]

lemma turn_twice (t : ℝ) : Function.Involutive (turn t) := by
  intro v
  funext a
  rcases bit_cases a with rfl|rfl
  · simp only [turn_zero,turn_one]
    linear_combination v 0 * Real.sin_sq_add_cos_sq t
  · simp only [turn_zero,turn_one]
    linear_combination v 1 * Real.sin_sq_add_cos_sq t

lemma turn_radius (t : ℝ) (v : Plane) : radiusSq (turn t v) = radiusSq v := by
  simp only [radiusSq,turn_zero,turn_one]
  linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.sin_sq_add_cos_sq t

lemma turn_period (v : Plane) : turn (2 * Real.pi) v = turn 0 v := by
  funext a
  rcases bit_cases a with rfl|rfl <;> simp

def tangent (v : Plane) : Plane := fun a => if a = 0 then -v 1 else v 0

lemma tangent_mul (v : Plane) (a b : Bit) :
    tangent v a * tangent v b = (if a = b then radiusSq v else 0) - v a * v b := by
  rcases bit_cases a with rfl|rfl <;> rcases bit_cases b with rfl|rfl <;>
    simp [tangent,radiusSq] <;> ring

lemma turn_deriv (v : Plane) (a : Bit) (t : ℝ) :
    HasDerivAt (fun u => turn u v a) (tangent (turn t v) a) t := by
  rcases bit_cases a with rfl|rfl
  · convert! ((Real.hasDerivAt_cos t).const_mul (v 0)).fun_add
      ((Real.hasDerivAt_sin t).const_mul (v 1)) using 1
    simp [tangent]
    ring
  · convert! ((Real.hasDerivAt_sin t).const_mul (v 0)).fun_sub
      ((Real.hasDerivAt_cos t).const_mul (v 1)) using 1
    simp [tangent]

lemma turn_cont (v : Plane) (a : Bit) : Continuous fun t => turn t v a :=
  continuous_iff_continuousAt.mpr fun t => (turn_deriv v a t).continuousAt

lemma tangent_deriv (v : Plane) (a : Bit) (t : ℝ) :
    HasDerivAt (fun u => tangent (turn u v) a) (-(turn t v a)) t := by
  rcases bit_cases a with rfl|rfl
  · simpa only [tangent,if_pos,if_false,one_ne_zero] using (turn_deriv v 1 t).fun_neg
  · simpa only [tangent,if_pos,if_false,one_ne_zero] using turn_deriv v 0 t

variable {ι : Type} [DecidableEq ι]

def angular (v : Plane) (S : Finset ι) (c : ι → Bit) :=
  ∫ t in (0:ℝ)..(2 * Real.pi), ∏ i ∈ S, turn t v (c i)

lemma angular_rec (v : Plane) (S : Finset ι) (c : ι → Bit) (i : ι) (hi : i ∈ S) :
    S.card * angular v S c =
      ∑ j ∈ S.erase i, if c i = c j then radiusSq v * angular v ((S.erase i).erase j) c else 0 := by
  let T := S.erase i
  let P (U : Finset ι) (t : ℝ) := ∏ j ∈ U, turn t v (c j)
  let F (t : ℝ) := tangent (turn t v) (c i) * P T t
  let G (j : ι) (t : ℝ) := if c i = c j then radiusSq v * P (T.erase j) t else 0
  have hp (U : Finset ι) : Continuous (P U) := continuous_finsetProd _ fun _ _ => turn_cont _ _
  have hg (j : ι) : Continuous (G j) := by
    by_cases h : c i = c j
    · simp only [G,if_pos h]; exact continuous_const.mul (hp _)
    · simp only [G,if_neg h]; exact continuous_const
  have hsum : Continuous (fun t => ∑ j ∈ T, G j t) := continuous_finsetSum _ fun j _ => hg j
  have hd (t : ℝ) : HasDerivAt F ((∑ j ∈ T, G j t) - S.card * P S t) t := by
    have hdP : HasDerivAt (P T)
        (∑ j ∈ T, P (T.erase j) t * tangent (turn t v) (c j)) t :=
      HasDerivAt.fun_finsetProd (f := fun j u => turn u v (c j)) fun _ _ => turn_deriv _ _ _
    refine (tangent_deriv v (c i) t |>.mul hdP).congr_deriv ?_
    have he (j : ι) (hj : j ∈ T) :
        tangent (turn t v) (c i) * (P (T.erase j) t * tangent (turn t v) (c j)) =
          G j t - P S t := by
      have h1 : P S t = turn t v (c i) * P T t := (Finset.mul_prod_erase _ _ hi).symm
      have h2 : P T t = turn t v (c j) * P (T.erase j) t := (Finset.mul_prod_erase _ _ hj).symm
      rw [h1,h2,mul_left_comm,tangent_mul,turn_radius]
      by_cases h : c i = c j <;> simp only [G,h,if_pos,if_false] <;> ring
    have he' : P S t = turn t v (c i) * P T t := (Finset.mul_prod_erase _ _ hi).symm
    rw [Finset.mul_sum, Finset.sum_congr rfl he, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, neg_mul, ← he']
    have hc : (T.card:ℝ) + 1 = S.card := by exact_mod_cast Finset.card_erase_add_one hi
    rw [← hc]
    ring
  have hper : F (2 * Real.pi) = F 0 := by simp only [F,P,turn_period]
  have hc : Continuous (fun t => (S.card:ℝ) * P S t) := continuous_const.mul (hp S)
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * Real.pi)
    (fun t _ => hd t) ((hsum.sub hc).intervalIntegrable _ _)
  rw [hper,sub_self,intervalIntegral.integral_sub (hsum.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun j _ => (hg j).intervalIntegrable _ _),sub_eq_zero] at hI
  refine hI.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
  by_cases h : c i = c j
  · simp only [G,if_pos h,intervalIntegral.integral_const_mul]
    rfl
  · simp [G,h]

end
end ConformalQFT.Lattice.Uniqueness.Tangle
