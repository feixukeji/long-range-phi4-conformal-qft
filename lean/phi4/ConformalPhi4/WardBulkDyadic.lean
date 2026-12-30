import ConformalPhi4.WardActivitySeries
import Mathlib.Analysis.SpecificLimits.Normed

/-! A differentiation criterion for maps on a real box. The second
increment estimate follows from two successive complex line estimates. -/
open Filter Topology
namespace ConformalPhi4.BMS
noncomputable section
set_option maxHeartbeats 1200000
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {r C M : ℝ} {f : E → V}

structure MixedIncrements (f : E → V) (r C M : ℝ) : Prop where
  radius : 0 < r
  const : 0 ≤ C
  first : ∀ u, ‖u‖ ≤ r → ‖f u - f 0‖ ≤ M * ‖u‖
  second : ∀ u v, ‖u‖ ≤ r → ‖v‖ ≤ r →
    ‖(f (u+v) - f v) - (f u - f 0)‖ ≤ C*‖u‖*‖v‖

namespace MixedIncrements
variable (H : MixedIncrements f r C M)

def small (n : ℕ) (x : E) := ((2:ℝ)^n)⁻¹ • x

def sec (f : E → V) (x : E) (n : ℕ) :=
  (2:ℝ)^n • (f (small n x) - f 0)

lemma small_norm (n : ℕ) (x : E) : ‖small n x‖ = ‖x‖/2^n := by
  rw [small,norm_smul,Real.norm_of_nonneg (by positivity),div_eq_inv_mul]

lemma small_le (n : ℕ) (x : E) : ‖small n x‖ ≤ ‖x‖ := by
  rw [small_norm]
  exact div_le_self (norm_nonneg _) (one_le_pow₀ one_le_two)

lemma small_limit (x : E) : Tendsto (fun n => ‖small n x‖) atTop (𝓝 0) := by
  simp_rw [small_norm,div_eq_mul_inv,← inv_pow]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹)
    (by norm_num)).const_mul ‖x‖

lemma double (n : ℕ) (x : E) : small n x = small (n+1) x + small (n+1) x := by
  unfold small
  rw [← add_smul,pow_succ]
  congr 1; field_simp; ring

include H

lemma sec_dist (n : ℕ) (x : E) (hx : ‖small (n+1) x‖ ≤ r) :
    dist (sec f x n) (sec f x (n+1)) ≤ (C*‖x‖^2) / 2 / 2^n := by
  let y := small (n+1) x
  have he : sec f x n - sec f x (n+1) = (2:ℝ)^n • ((f (y+y)-f y)-(f y-f 0)) := by
    rw [sec,sec,double,pow_succ,mul_smul,two_smul]
    unfold y
    rw [← smul_sub]; congr 1; abel
  rw [dist_eq_norm,he,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (H.second y y hx hx) (by positivity : (0:ℝ) ≤ 2^n)).trans ?_
  unfold y
  rw [small_norm,pow_succ]
  have := H.const
  field_simp
  nlinarith [mul_nonneg H.const (sq_nonneg ‖x‖)]

lemma sec_limit [CompleteSpace V] (x : E) :
    ∃ a, Tendsto (sec f x) atTop (𝓝 a) := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp ((small_limit x).eventually_le_const H.radius)
  let g := fun n => sec f x (n+m)
  have hd (n : ℕ) : dist (g n) (g (n+1)) ≤ (C*‖x‖^2) / 2 / 2^n := by
    unfold g
    rw [show n+1+m=n+m+1 by omega]
    refine (H.sec_dist _ _ (hm _ (by omega))).trans ?_
    have := H.const
    gcongr <;> first | norm_num | omega
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two hd)
  exact ⟨a,(tendsto_add_atTop_iff_nat m).mp ha⟩

lemma sec_error {x : E} {a : V} (ht : Tendsto (sec f x) atTop (𝓝 a)) (hx : ‖x‖ ≤ r) :
    ‖f x - f 0 - a‖ ≤ C * ‖x‖^2 := by
  have h := dist_le_of_le_geometric_two_of_tendsto₀
    (fun n => H.sec_dist n x ((small_le _ _).trans hx)) ht
  simpa only [sec,small,pow_zero,inv_one,one_smul,dist_eq_norm] using h

end MixedIncrements
end
end ConformalPhi4.BMS
