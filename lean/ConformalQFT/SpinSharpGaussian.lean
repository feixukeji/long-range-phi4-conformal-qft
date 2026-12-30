import ConformalQFT.SpinSharpCosh
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Gaussian smoothing of the block distribution. The test functions
may grow as the exponential of a quadratic. A midpoint estimate will
remove the smoothing without any bounded-spin assumption. -/
namespace ConformalQFT.Lattice.SpinSharp
open MeasureTheory Set Filter Topology Real
noncomputable section
set_option maxHeartbeats 1200000
variable {I : Type} [Fintype I]

def Q (x : I → ℝ) := ∑ i, (x i)^2
lemma qnn (x : I → ℝ) : 0 ≤ Q x := Finset.sum_nonneg fun _ _ => sq_nonneg _
lemma qcoord (x : I → ℝ) (i : I) : x i ^ 2 ≤ Q x :=
  Finset.single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
lemma qcont : Continuous (Q (I := I)) := by unfold Q; fun_prop

lemma qshift (x z : I → ℝ) (t : ℝ) : Q (x+t • z) ≤ 2 * Q x + 2*t^2*Q z := by
  unfold Q
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  nlinarith [sq_nonneg (x i-t*z i)]

lemma qgauss (a : ℝ) (ha : 0 < a) :
    Integrable (fun x : I → ℝ => exp (-a * Q x)) := by
  simp only [Q,Finset.mul_sum,Real.exp_sum]
  rw [volume_pi]
  exact Integrable.fintype_prod (f := fun _ (r : ℝ) => exp (-a*r^2))
    fun _ => integrable_exp_neg_mul_sq ha

def smooth (b : ℝ) (n : ℕ) (x : I → ℝ) :=
  exp (-(∑ i, blockCost n (b*x i)))

lemma smooth_cont (b : ℝ) (n : ℕ) : Continuous (smooth (I := I) b n) := by
  unfold smooth blockCost
  exact (continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_defect.comp (by fun_prop))).neg.rexp

lemma smooth_bound {b : ℝ} (hb : 0 < b) (C K : ℝ) (hK : 0 < K) :
    ∃ B : (I → ℝ) → ℝ, Integrable B ∧ ∀ᶠ n in atTop, ∀ x : I → ℝ,
      smooth b n x * exp (C+K*Q x) ≤ B x := by
  obtain ⟨D,hD⟩ := cost_lower ((K+1)/b^2) (by positivity)
  refine ⟨fun x => exp (C + ∑ _ : I, D) * exp (-1 * Q x),
    (qgauss 1 one_pos).const_mul _,?_⟩
  filter_upwards [hD] with n hn x
  rw [smooth,← exp_add,← exp_add,exp_le_exp]
  have h (i : I) : (K+1)*(x i)^2 - D ≤ blockCost n (b*x i) := by
    convert hn (b*x i) using 1
    field_simp
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at ht
  unfold Q
  linarith

lemma smooth_limit {b : ℝ} (hb : 0 < b) {f : (I → ℝ) → ℝ} (hf : Continuous f)
    {C K : ℝ} (hK : 0 < K) (hg : ∀ x, ‖f x‖ ≤ exp (C+K*Q x)) :
    Tendsto (fun n => ∫ x, smooth b n x * f x) atTop
      (𝓝 (∫ x, exp (-(∑ i, (b*x i)^4/12)) * f x)) := by
  obtain ⟨B,hB,h⟩ := smooth_bound (I := I) hb C K hK
  refine tendsto_integral_filter_of_dominated_convergence B
    (Eventually.of_forall fun n => ((smooth_cont b n).mul hf).aestronglyMeasurable)
    ?_ hB (ae_of_all _ fun x => ?_)
  · filter_upwards [h] with n hn
    refine ae_of_all _ fun x => ?_
    rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ smooth b n x from (exp_pos _).le)]
    exact (mul_le_mul_of_nonneg_left (hg x) (exp_pos _).le).trans (hn x)
  · exact ((tendsto_finsetSum Finset.univ fun i _ => cost_limit (b*x i)).neg.rexp).mul_const (f x)

private lemma normQ (x : I → ℝ) {R : ℝ} (hR : 0 < R) (h : Q x ≤ R) :
    ‖x‖ ≤ R+1 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ R+1)).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by nlinarith [qcoord x i,sq_nonneg (x i+1)],
    by nlinarith [qcoord x i,sq_nonneg (x i-1)]⟩

theorem test_shift {f : ℝ → (I → ℝ) → ℝ} (hf : Continuous (Function.uncurry f))
    {C K : ℝ} (hK : 0 < K)
    (hg : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, ‖f t x‖ ≤ exp (C+K*Q x))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ v z : I → ℝ,
      ‖f t (v-t • z) - f 0 (v+t • z)‖ ≤ ε * exp ((2*K+1)*Q v + 3/2*Q z) := by
  let R := |C+log 2-log ε|+1
  have hR : 0 < R := by unfold R; positivity
  let B := Metric.closedBall (0 : I → ℝ) (R+1)
  have hc : IsCompact (B ×ˢ B) := (isCompact_closedBall ..).prod (isCompact_closedBall ..)
  have hu : ∀ᶠ t in 𝓝 (0:ℝ), ∀ p ∈ B ×ˢ B,
      ‖f t (p.1-t • p.2) - f 0 (p.1+t • p.2)‖ < ε := by
    apply hc.eventually_forall_of_forall_eventually
    intro p _
    have h : Continuous (fun y : ℝ × ((I → ℝ) × (I → ℝ)) =>
        ‖f y.1 (y.2.1-y.1 • y.2.2) - f 0 (y.2.1+y.1 • y.2.2)‖) := by
      exact ((hf.comp (continuous_fst.prodMk (by fun_prop))).sub
        (hf.comp (continuous_const.prodMk (by fun_prop)))).norm
    exact h.continuousAt.eventually (gt_mem_nhds (by simpa using he))
  have ht : ∀ᶠ t in 𝓝 (0:ℝ), 2*K*t^2 < 1/2 := by
    exact (show Continuous (fun t : ℝ => 2*K*t^2) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by norm_num))
  filter_upwards [hu.filter_mono nhdsWithin_le_nhds, ht.filter_mono nhdsWithin_le_nhds,
    Ioc_mem_nhdsGT zero_lt_one] with t hu ht ht' v z
  have hv := qnn v
  have hz := qnn z
  by_cases h : Q v + Q z ≤ R
  · have hB (x : I → ℝ) (hx : Q x ≤ R) : x ∈ B := by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact normQ x hR hx
    exact (hu (v,z) ⟨hB v (by linarith),hB z (by linarith)⟩).le.trans
      (le_mul_of_one_le_right he.le (one_le_exp_iff.mpr (by positivity)))
  have haux {x : I → ℝ} (hx : Q x ≤ 2*Q v + 2*t^2*Q z) :
      exp (C+K*Q x) ≤ exp (C+2*K*Q v + 1/2*Q z) := by
    rw [exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hx hK.le,mul_le_mul_of_nonneg_right ht.le hz]
  refine (norm_sub_le ..).trans ((add_le_add
    ((hg t ⟨ht'.1.le,ht'.2⟩ _).trans (haux (x := v-t • z) ?_))
    ((hg 0 ⟨le_rfl,zero_le_one⟩ _).trans (haux (qshift v z t)))).trans ?_)
  · simpa [sub_eq_add_neg] using qshift v z (-t)
  rw [← two_mul,← exp_log (by norm_num : (0:ℝ) < 2),← exp_add,← exp_log he,← exp_add,exp_le_exp]
  rw [exp_log (by norm_num : (0:ℝ) < 2)]
  unfold R at h
  linarith [le_abs_self (C+log 2-log ε)]

end
end ConformalQFT.Lattice.SpinSharp
