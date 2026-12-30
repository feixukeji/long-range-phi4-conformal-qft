import ConformalQFT.RadialGapDecay
import Mathlib.LinearAlgebra.Lagrange

/-! Recover one field at a time by interpolating the real exponential.
The nodes have absolute value at most one. -/
namespace ConformalQFT.Radial.Interpolation
open MeasureTheory Filter Topology ConformalPhi4 Finset
noncomputable section
set_option maxHeartbeats 1400000

def node (p i : ℕ) : ℝ := i / ((p:ℝ)+1)
def coeff (p i : ℕ) : ℝ := (Lagrange.basis (range p) (node p) i).coeff 1
def total (p : ℕ) := ∑ i ∈ range p, |coeff p i|

lemma node_le {i p : ℕ} (hi : i ∈ range p) : |node p i| ≤ 1 := by
  unfold node
  rw [abs_of_nonneg (by positivity),div_le_one (by positivity)]
  exact (Nat.cast_le.mpr (mem_range.mp hi).le).trans (by simp)

lemma exact_power {p j : ℕ} (hj : j ∈ range p) :
    (∑ i ∈ range p, coeff p i * node p i ^ j) = if 1 = j then 1 else 0 := by
  have hi : Set.InjOn (node p) (range p) := by
    intro i _ k _ h
    have h₀ : (p:ℝ)+1 ≠ 0 := by positivity
    exact Nat.cast_injective (R := ℝ) ((div_left_inj' h₀).mp h)
  have ht : (Polynomial.X ^ j : Polynomial ℝ).degree < (range p).card := by
    rw [Polynomial.degree_X_pow,card_range]
    exact_mod_cast mem_range.mp hj
  have h := congrArg (fun P : Polynomial ℝ => P.coeff 1) (Lagrange.eq_interpolate hi ht)
  simp only [Polynomial.coeff_X_pow,Lagrange.interpolate_apply,Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul,Polynomial.eval_pow,Polynomial.eval_X] at h
  exact (sum_congr rfl fun _ _ => mul_comm ..).trans h.symm

lemma exact_exp {p : ℕ} (hp : 1 < p) (x : ℝ) :
    (∑ i ∈ range p, coeff p i * ∑ j ∈ range p, (node p i * x)^j / j.factorial) = x := by
  simp_rw [mul_sum]
  rw [sum_comm]
  have h (j) (hj : j ∈ range p) :
      (∑ i ∈ range p, coeff p i * ((node p i*x)^j / j.factorial)) =
        (if 1 = j then (1:ℝ) else 0) * (x^j/j.factorial) := by
    rw [← exact_power hj,sum_mul]
    exact sum_congr rfl fun _ _ => by rw [mul_pow]; ring
  rw [sum_congr rfl h,sum_eq_single_of_mem 1 (mem_range.mpr hp)]
  · simp
  intro j _ hj
  rw [if_neg hj.symm,zero_mul]

lemma remainder (p : ℕ) (x : ℝ) :
    |Real.exp x - ∑ j ∈ range p, x^j / j.factorial| ≤ |x|^p * Real.exp |x| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x:ℂ) p
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  push_cast
  simpa only [Complex.norm_real,Real.norm_eq_abs] using h

lemma approximation {p : ℕ} (hp : 1 < p) {h : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 1) (x : ℝ) :
    |(∑ i ∈ range p, coeff p i * Real.exp (node p i*h*x)) - h*x| ≤
      total p * (h^p * (p.factorial * Real.exp (2*|x|))) := by
  have he := exact_exp hp (h*x)
  rw [← he]
  simp only [mul_assoc (node p _),← sum_sub_distrib,← mul_sub]
  rw [total,sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ((remainder _ _).trans ?_) (abs_nonneg _)
  have hl : |node p i * (h*x)| ≤ h * |x| := by
    rw [abs_mul,abs_mul,abs_of_nonneg hh]
    exact mul_le_of_le_one_left (by positivity) (node_le hi)
  have hx := hl.trans (mul_le_of_le_one_left (abs_nonneg x) hh')
  have hm := (div_le_iff₀ (by positivity : 0 < (p.factorial:ℝ))).mp
    (Real.pow_div_factorial_le_exp _ (abs_nonneg x) p)
  refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hl p) (Real.exp_le_exp.mpr hx)
    (Real.exp_pos _).le (by positivity)).trans ?_
  rw [mul_pow,two_mul,Real.exp_add]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (pow_nonneg hh p))
    (Real.exp_pos _).le).trans_eq (by ring)

lemma choose_order {γ β : ℝ} (h : β < γ) :
    ∃ (p : ℕ) (a : ℝ), 1 < p ∧ 0 < a ∧ β+a < γ ∧ β+a ≤ p*a := by
  let a := (γ-β)/2
  have ha : 0 < a := half_pos (sub_pos.mpr h)
  obtain ⟨n,hn⟩ := exists_nat_ge ((β+a)/a)
  exact ⟨n+2,a,by omega,ha,by unfold a; linarith,by
    push_cast; linarith [(div_le_iff₀ ha).mp hn]⟩

lemma optimize {γ β a t X H K : ℝ} {p : ℕ}
    (hH : 0 ≤ H) (hK : 0 ≤ K) (ht : 0 ≤ t) (hγ : β+a < γ) (hp : β+a ≤ p*a)
    (h : Real.exp (-t*a) * |X| ≤ H * Real.exp (-t*γ) + K * Real.exp (-t*a)^p) :
    |X| ≤ (H+K) * Real.exp (-t*β) := by
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-t*a))
  refine h.trans ?_
  rw [add_mul,mul_add,← Real.exp_nat_mul,mul_left_comm _ H,mul_left_comm (Real.exp _) K,
    ← Real.exp_add]
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by nlinarith [mul_le_mul_of_nonneg_left hγ.le ht])) hH)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by nlinarith [mul_le_mul_of_nonneg_left hp ht])) hK)

end
end ConformalQFT.Radial.Interpolation
