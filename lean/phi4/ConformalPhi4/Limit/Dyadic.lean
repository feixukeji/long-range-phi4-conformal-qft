import ConformalPhi4.Limit.Proposition41
import ConformalPhi4.Limit.Tight
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! 紧性用的单位分解。每层取尺度 2⁻ⁱ 的磨光，余项中最后十六个差分
各换取一个小尺度因子。前面任意多步只用同阶估计。 -/
open MeasureTheory Filter Topology
open scoped ContDiff
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff

def ballBump : ContDiffBump (0:R3) := ⟨1/2,1,by norm_num,by norm_num⟩

def kernel0 : Sm :=
  ⟨ballBump.normed volume ∘ euclid, ballBump.contDiff_normed.comp euclid.contDiff⟩

def dyadic (i : ℕ) : Sm := scl (((2:ℝ)^i)^3) (2^i) kernel0

lemma dyadic_pos (i : ℕ) (x : E3) : 0 ≤ (dyadic i : E3 → ℝ) x :=
  mul_nonneg (by positivity) (ballBump.nonneg_normed _)

lemma dyadic_mass (i : ℕ) : (∫ x, (dyadic i : E3 → ℝ) x) = 1 := by
  have hm : (∫ x, (kernel0 : E3 → ℝ) x) = 1 := by
    rw [← int_R3]; exact ballBump.integral_normed
  simp only [dyadic,scl_apply]
  rw [integral_const_mul,Measure.integral_comp_smul volume (kernel0 : E3 → ℝ) (2^i),
    show Module.finrank ℝ E3 = 3 by simp,abs_of_pos (by positivity),smul_eq_mul,hm,mul_one,
    mul_inv_cancel₀ (by positivity)]

lemma dyadic_support (i : ℕ) {x : E3} (h : (dyadic i : E3 → ℝ) x ≠ 0) :
    ‖euclid x‖ ≤ (1/2:ℝ)^i := by
  have hm : euclid ((2:ℝ)^i • x) ∈ Function.support (ballBump.normed volume) :=
    right_ne_zero_of_mul h
  rw [ballBump.support_normed_eq,Metric.mem_ball,dist_zero_right,map_smul,
    norm_smul,Real.norm_of_nonneg (by positivity)] at hm
  rw [div_pow,one_pow,le_div_iff₀ (by positivity),mul_comm]
  exact hm.le

lemma dyadic_small (i : ℕ) {x : E3} (h : (dyadic i : E3 → ℝ) x ≠ 0) :
    ‖x‖ ≤ (1/2:ℝ)^i :=
  ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    (fun j => PiLp.norm_apply_le (euclid x) j)).trans (dyadic_support i h)

lemma dyadic_cs (i : ℕ) : Cs (dyadic i) := by
  refine HasCompactSupport.intro (isCompact_closedBall 0 ((1/2:ℝ)^i)) fun x hx => ?_
  exact by_contra fun h => hx (Metric.mem_closedBall.mpr (by
    rw [dist_zero_right]; exact dyadic_small i h))

def dTest (i : ℕ) := sch (dyadic i) (dyadic_cs i)

lemma dTest_support (i : ℕ) : tsupport (dTest i) ⊆ Metric.closedBall 0 1 := by
  refine closure_minimal (fun x hx => Metric.mem_closedBall.mpr ?_) Metric.isClosed_closedBall
  rw [dist_zero_right]
  exact (dyadic_support i (x := WithLp.ofLp x) hx).trans
    (pow_le_one₀ (by norm_num) (by norm_num))

lemma dTest_compact (i : ℕ) : HasCompactSupport (dTest i) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (dTest_support i)

theorem dTest_bounded : ∃ M : ℝ, 0 ≤ M ∧ ∀ i : ℕ, ∀ c : ℝ, |c| ≤ (512^i)⁻¹ →
    BoundedTest 1 M (c • dTest i) := by
  obtain ⟨_,M,h⟩ := boundedTest_of_compact (dTest_compact 0)
  have he : raw (dTest 0) = kernel0 := by
    change dyadic 0 = kernel0
    ext x; simp [dyadic]
  refine ⟨M,h.2.1,fun i c hc =>
    ⟨(tsupport_smul_subset_right (fun _ : R3 => c) (dTest i)).trans (dTest_support i),h.2.1,fun a ha x => ?_⟩⟩
  have ht : a 0 + a 1 + a 2 ≤ 6 := (Finset.mem_filter.mp ha).2
  have hb := h.2.2 a ha ((2:ℝ)^i • x)
  rw [he] at hb
  have hr : raw (c • dTest i) = c • dyadic i := rfl
  rw [hr,map_smul,dyadic,pa_scl]
  change |c * (_ * _)| ≤ _
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((2:ℝ)^i)^3 * (2^i)^(a 0 + a 1 + a 2)),← mul_assoc]
  refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans hb
  have ht' : ((2:ℝ)^i)^3 * (2^i)^(a 0 + a 1 + a 2) ≤ 512^i := by
    rw [← pow_add,← pow_mul,mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity)
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 3 + (a 0 + a 1 + a 2) ≤ 9)).trans
        (by norm_num)) _
  exact (mul_le_mul hc ht' (by positivity) (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))

def wt4 (x : E3) : ℝ := (1 + ‖x‖)^(-(4:ℝ))

lemma wt4_pos (x : E3) : 0 < wt4 x := by unfold wt4; positivity

lemma wt4_int : Integrable wt4 :=
  integrable_one_add_norm (by simp; norm_num)

lemma wt4_move {x y : E3} (h : y ∈ Metric.closedBall x 1) : wt4 y ≤ 16 * wt4 x := by
  rw [Metric.mem_closedBall, dist_comm,dist_eq_norm] at h
  have ht : 1 + ‖x‖ ≤ 2 * (1 + ‖y‖) := by linarith [norm_sub_norm_le x y,norm_nonneg y]
  rw [wt4,wt4,Real.rpow_neg (by positivity),Real.rpow_neg (by positivity),Real.rpow_ofNat,Real.rpow_ofNat]
  rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  simpa only [mul_pow,show (2:ℝ)^4 = 16 by norm_num] using pow_le_pow_left₀ (by positivity) ht 4

def Weighted (n : ℕ) (B : ℝ) (u : Sm) :=
  ∀ l : List (Fin 3), l.length ≤ n → ∀ x, |(pw l u : E3 → ℝ) x| ≤ B * wt4 x

set_option maxRecDepth 6000 in
lemma raw_weighted (f : Test) : Weighted 16 (2^16 * SchwartzSep.P R3 16 f) (raw f) := by
  intro l hl x
  have h := Smear.P_one_add 16 f (by decide : 4 ≤ 16) hl (euclid x)
  have he (ν : Fin 3) : ‖euclid (ev ν)‖ = 1 := by
    have e : euclid (ev ν) = EuclideanSpace.single ν 1 := by
      ext i; simp [ev,euclid,PiLp.single_apply]
    simp [e]
  let T := iteratedFDeriv ℝ l.length f (euclid x)
  have hv : |(pw l (raw f) : E3 → ℝ) x| ≤ ‖T‖ := by
    have ht := iter_word (raw f) l.length l.get x
    rw [List.ofFn_get] at ht
    rw [← ht,← Real.norm_eq_abs]
    change ‖iteratedFDeriv ℝ l.length (f ∘ euclid.toContinuousLinearMap) x _‖ ≤ _
    rw [euclid.toContinuousLinearMap.iteratedFDeriv_comp_right (f.smooth l.length) _ le_rfl]
    exact (T.le_opNorm (fun i => euclid (ev (l.get i)))).trans_eq (by simp only [he,Finset.prod_const_one,mul_one])
  have hs : ‖x‖ ≤ ‖euclid x‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    (fun i => PiLp.norm_apply_le (euclid x) i)
  rw [wt4,Real.rpow_neg (by positivity),Real.rpow_ofNat,← div_eq_mul_inv,
    le_div_iff₀ (by positivity),mul_comm]
  refine le_trans ?_ h
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add_right hs 1) 4) hv
    (abs_nonneg _) (by positivity)

end
end ConformalPhi4.Limit
