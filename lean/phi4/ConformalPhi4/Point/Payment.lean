import ConformalPhi4.Point.Expense

/-! 连续尺度账目。以最近距离除以当前格距得到 x。
sqrt(x)/(1+sqrt(x)) 的层间差给出总和不超过一的支出。
这样不需要每个标签分别选择整数分离尺度。 -/
open Finset MeasureTheory Filter Topology
namespace ConformalPhi4.Point
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Dynamics Volume Labels
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {R x y d a : ℝ} {r k : ℕ}

def ratio (P : Plan N) (R : ℝ) (k : ℕ) := R / (P.L:ℝ)^k
def reserve (x : ℝ) := Real.sqrt x / (1+Real.sqrt x)
def installment (x : ℝ) := Real.sqrt x / (2*(1+Real.sqrt x)^2)

lemma ratio_pos (P : Plan N) (hR : 0 < R) (k : ℕ) : 0 < ratio P R k :=
  div_pos hR (pow_pos (zero_lt_one.trans P.L1) _)
lemma reserve_le (x : ℝ) : reserve x ≤ 1 :=
  (div_le_one (by positivity)).mpr (le_add_of_nonneg_left zero_le_one)
lemma installment_pos (hx : 0 < x) : 0 < installment x := by unfold installment; positivity

lemma installment_step (hR : 0 < R) (P : Plan N) (k : ℕ) :
    installment (ratio P R k) + reserve (ratio P R (k+1)) ≤ reserve (ratio P R k) := by
  let u := Real.sqrt (ratio P R k)
  let v := Real.sqrt (ratio P R (k+1))
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have h : 2*v ≤ u := by
    have ht : 4 * ratio P R (k+1) ≤ ratio P R k := by
      have hl : (4:ℝ) ≤ P.L := (by norm_num : (4:ℝ) ≤ 65536).trans P.large
      have h₀ := zero_lt_one.trans P.L1
      rw [ratio,ratio,pow_succ]
      field_simp
      linarith
    nlinarith only [hu,hv,ht,show u^2 = ratio P R k from Real.sq_sqrt (ratio_pos P hR _).le,
      show v^2 = ratio P R (k+1) from Real.sq_sqrt (ratio_pos P hR _).le]
  change u / (2*(1+u)^2) + v/(1+v) ≤ u/(1+u)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h hu]

lemma installment_le (hR : 0 < R) (P : Plan N) (k : ℕ) :
    installment (ratio P R k) ≤ reserve (ratio P R k) :=
  (le_add_of_nonneg_right (show 0 ≤ reserve (ratio P R (k+1)) by unfold reserve; positivity)).trans
    (installment_step hR P k)

private lemma cubic (hx : 0 < x) (h₁ : 1/2 ≤ a) (h₂ : a ≤ 2) :
    x^a ≤ 8 * (max 1 x)^3 * installment x := by
  have hp : 0 < Real.sqrt x := by positivity
  have hm : Real.sqrt x ≤ Real.sqrt (max 1 x) := Real.sqrt_le_sqrt (le_max_right ..)
  have hn : 1 ≤ Real.sqrt (max 1 x) := Real.one_le_sqrt.mpr (le_max_left ..)
  have ht : (1+Real.sqrt x)^2 ≤ 4 * max 1 x :=
    (pow_le_pow_left₀ (by positivity) (by linarith : 1+Real.sqrt x ≤ 2*Real.sqrt (max 1 x)) 2).trans_eq
      (by rw [mul_pow,Real.sq_sqrt (by positivity)]; ring)
  have hu : x^(a-(1/2:ℝ)) ≤ (max 1 x)^2 := by
    refine (Real.rpow_le_rpow hx.le (le_max_right 1 x) (sub_nonneg.mpr h₁)).trans ?_
    exact (Real.rpow_le_rpow_of_exponent_le (le_max_left ..)
      (by linarith : a-1/2 ≤ ((2:ℕ):ℝ))).trans_eq (Real.rpow_natCast ..)
  have he : x^a = x^(a-(1/2:ℝ)) * Real.sqrt x := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hx,sub_add_cancel]
  rw [he,installment,← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hu hp.le)
    (mul_le_mul_of_nonneg_left ht zero_le_two) (by positivity) (by positivity)).trans_eq (by ring)

def absorbSlope (r : ℕ) := Real.log 2 * loss r / (6*((r:ℝ)+1))
def absorbCap (r : ℕ) := 8*(6*(2 + (absorbSlope r)⁻¹))^3

lemma slope_pos (r : ℕ) : 0 < absorbSlope r :=
  div_pos (mul_pos (Real.log_pos one_lt_two) (loss_pos _)) (by positivity)
lemma absorb_pos (r : ℕ) : 0 < absorbCap r := by
  have := slope_pos r
  unfold absorbCap; positivity

theorem absorb_scale (r : ℕ) (hx : 0 < x) (hd : 0 ≤ d) (hs : x ≤ 6*(d+2))
    (h₁ : 1/2 ≤ a) (h₂ : a ≤ 2) :
    x^a ≤ absorbCap r * installment x * stretch r d := by
  let c := absorbSlope r
  have hc : 0 < c := slope_pos _
  have he : 1 ≤ Real.exp (c*d) := Real.one_le_exp (mul_nonneg hc.le hd)
  have hb : max 1 x ≤ 6*(2+c⁻¹)*Real.exp (c*d) := by
    have ht : d ≤ c⁻¹ * Real.exp (c*d) :=
      (inv_mul_cancel_left₀ hc.ne' d).symm.le.trans (mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (by positivity))
    refine (max_le (by linarith : 1 ≤ 6*(d+2)) hs).trans ?_
    linarith
  have h₃ : Real.exp (c*d)^3 = stretch r d := by
    rw [← Real.exp_nat_mul,stretch,Real.rpow_def_of_pos zero_lt_two]
    unfold c absorbSlope
    apply congrArg Real.exp
    push_cast
    field_simp
    ring
  refine (cubic hx h₁ h₂).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb 3) (by norm_num : (0:ℝ) ≤ 8))
      (installment_pos hx).le).trans_eq ?_)
  rw [mul_pow,h₃]
  unfold absorbCap c
  ring

end
end ConformalPhi4.Point
