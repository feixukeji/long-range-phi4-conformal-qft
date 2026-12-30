import ConformalPhi4.Limit.ScaleDerivative

/-! 二进环带截断。将 Determined.exists_cs 的乘积估计保留任意尾部幂次，
以便统一控制伸缩到固定球后的每层检验函数。 -/
open MeasureTheory Filter Topology
open scoped SchwartzMap ContDiff
namespace ConformalPhi4.Point
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Limit SchwartzSep
set_option maxHeartbeats 1200000

def bump : ContDiffBump (0 : R3) := ⟨1,2,one_pos,one_lt_two⟩
def rad (j : ℕ) : ℝ := 2^j
lemma rad_ge (j : ℕ) : 1 ≤ rad j := one_le_pow₀ one_le_two
lemma rad_pos (j : ℕ) : 0 < rad j := zero_lt_one.trans_le (rad_ge j)
lemma rad_succ (j : ℕ) : rad (j+1) = 2 * rad j := pow_succ' _ _

def window (j : ℕ) (x : R3) := bump ((rad j)⁻¹ • x)

lemma window_smooth (j : ℕ) : ContDiff ℝ ∞ (window j) :=
  bump.contDiff.comp (contDiff_const_smul _)

lemma window_cs (j : ℕ) : HasCompactSupport (window j) :=
  bump.hasCompactSupport.comp_homeomorph
    (Homeomorph.smulOfNeZero _ (inv_ne_zero (rad_pos j).ne'))

def trunc (j : ℕ) (f : Test) : Test :=
  ((window_cs j).mul_right (f' := ⇑f)).toSchwartzMap ((window_smooth j).mul f.smooth')

lemma trunc_apply (j : ℕ) (f : Test) (x : R3) : trunc j f x = window j x * f x := rfl

lemma trunc_cs (j : ℕ) (f : Test) : HasCompactSupport (trunc j f) :=
  (window_cs j).mul_right (f' := ⇑f)

lemma trunc_support (j : ℕ) (f : Test) {x : R3} (h : trunc j f x ≠ 0) : ‖x‖ ≤ 2 * rad j := by
  have hx : (rad j)⁻¹ • x ∈ Function.support bump := left_ne_zero_of_mul h
  rw [bump.support_eq,Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg
    (inv_pos.mpr (rad_pos j)).le,inv_mul_lt_iff₀ (rad_pos j)] at hx
  rw [mul_comm]
  exact hx.le

lemma window_one (j : ℕ) {x : R3} (hx : ‖x‖ ≤ rad j) : window j x = 1 := by
  apply bump.one_of_mem_closedBall
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr (rad_pos j)).le,inv_mul_le_iff₀ (rad_pos j)]
  simpa [bump] using hx

lemma trunc_abs (j : ℕ) (f : Test) (x : R3) : |trunc j f x| ≤ |f x| := by
  rw [trunc_apply,abs_mul,abs_of_nonneg (show 0 ≤ window j x from bump.nonneg)]
  exact mul_le_of_le_one_left (abs_nonneg _) bump.le_one

lemma trunc_at (f : Test) (x : R3) :
    Tendsto (fun j => trunc j f x) atTop (𝓝 (f x)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
    (eventually_ge_atTop ‖x‖)] with j hj
  rw [trunc_apply,window_one j hj,one_mul]

private lemma jet_bound (m : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ j i : ℕ, i ≤ m → ∀ x : R3,
    ‖iteratedFDeriv ℝ i (fun y => 1 - window j y) x‖ ≤ M := by
  let ψ : R3 → ℝ := fun x => 1 - bump x
  have hχ : ContDiff ℝ ∞ bump := bump.contDiff
  have hψ : ContDiff ℝ ∞ ψ := contDiff_const.sub hχ
  have hb (i : ℕ) : ∃ M, ∀ x, ‖iteratedFDeriv ℝ i ψ x‖ ≤ M := by
    obtain ⟨M,hM⟩ := (hχ.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)
      ).bounded_above_of_compact_support (bump.hasCompactSupport.iteratedFDeriv i)
    refine ⟨1 + M,fun x => ?_⟩
    have h : iteratedFDeriv ℝ i ψ x = iteratedFDeriv ℝ i (fun _ : R3 => (1:ℝ)) x -
        iteratedFDeriv ℝ i bump x :=
      iteratedFDeriv_sub_apply contDiff_const.contDiffAt (hχ.of_le (by exact_mod_cast le_top)).contDiffAt
    rw [h]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (hM x))
    cases i with
    | zero => simp
    | succ i => rw [iteratedFDeriv_const_of_ne (by omega)]; simp
  choose M hM using hb
  refine ⟨∑ i ∈ Finset.range (m+1), |M i|,by positivity,fun j i hi x => ?_⟩
  change ‖iteratedFDeriv ℝ i (fun y => ψ ((rad j)⁻¹ • y)) x‖ ≤ _
  rw [iteratedFDeriv_comp_const_smul _ (hψ.of_le (by exact_mod_cast le_top)),
    norm_smul,norm_pow,norm_inv,Real.norm_eq_abs,abs_of_pos (rad_pos j)]
  have hr : (rad j)⁻¹ ^ i ≤ 1 := pow_le_one₀ (inv_pos.mpr (rad_pos j)).le (inv_le_one_of_one_le₀ (rad_ge j))
  exact ((mul_le_of_le_one_left (norm_nonneg _) hr).trans (hM i _)).trans
    ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |M i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (by omega))))

theorem trunc_error (f : Test) (m d : ℕ) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ j, P R3 m (f - trunc j f) ≤ B / rad j ^ d := by
  obtain ⟨M,hM,hb⟩ := jet_bound m
  have hp := apply_nonneg (P R3 (m+d)) f
  refine ⟨2^m * (M * P R3 (m+d) f),by positivity,fun j => ?_⟩
  have hr := rad_pos j
  refine P_le (by positivity) fun k hk n hn x => ?_
  have he : (⇑(f - trunc j f) : R3 → ℝ) = fun y => (1 - window j y) * f y := by
    funext y; simp [trunc_apply,sub_mul]
  rw [he]
  by_cases hx : ‖x‖ < rad j
  · have h : (fun y => (1 - window j y) * f y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)]
        with y hy
      simp [window_one j (le_of_lt hy)]
    rw [(h.iteratedFDeriv ℝ n).self_of_nhds,iteratedFDeriv_fun_zero]
    simp; positivity
  have h := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) ((contDiff_const (c := (1:ℝ))).sub (window_smooth j))
    f.smooth' x (n := n) (by exact_mod_cast le_top)
  rw [le_div_iff₀ (by positivity),mul_comm _ (rad j ^ d),← mul_assoc]
  calc
    _ ≤ ‖x‖ ^ d * ‖x‖ ^ k * ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (fun y => 1 - window j y) x‖ *
          ‖iteratedFDeriv ℝ (n-i) f x‖ := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le (le_of_not_gt hx) d)
          (by positivity)) h (by positivity) (by positivity)
    _ = ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) *
          (‖iteratedFDeriv ℝ i (fun y => 1 - window j y) x‖ *
          (‖x‖ ^ (d+k) * ‖iteratedFDeriv ℝ (n-i) f x‖)) := by
        rw [Finset.mul_sum,pow_add]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * (M * P R3 (m+d) f) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.mem_range] at hi
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hb j i (by omega) x)
          (le_P (by omega) (by omega) f x) (by positivity) hM) (Nat.cast_nonneg _)
    _ = 2^n * (M * P R3 (m+d) f) := by
        rw [← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose]; push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hn) (by positivity)

theorem trunc_field (f : Test) (φ : Field R3) :
    Tendsto (fun j => φ (trunc j f)) atTop (𝓝 (φ f)) := by
  obtain ⟨m,N,hφ⟩ := FieldBorel.exists_bd φ
  obtain ⟨B,_,hb⟩ := trunc_error f m 1
  have ht : Tendsto (fun j => (N:ℝ) * (B / rad j ^ 1)) atTop (𝓝 0) := by
    simpa [rad] using (tendsto_const_nhds (x := B) |>.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))).const_mul (N:ℝ)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) ht
  rw [norm_sub_rev,← map_sub,Real.norm_eq_abs]
  exact (hφ _).trans (mul_le_mul_of_nonneg_left (hb j) (by positivity))

end
end ConformalPhi4.Point
