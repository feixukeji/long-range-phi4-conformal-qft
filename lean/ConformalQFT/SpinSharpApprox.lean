import ConformalQFT.SpinSharpBlock

/-! Removing the auxiliary Gaussian. With `v` the midpoint of the block
spin and the integration variable, the Gaussian at `v` absorbs the
translation error. Its integral costs just the dilation factor `2^d`. -/
namespace ConformalQFT.Lattice.SpinSharp
open MeasureTheory Set Filter Topology Real
noncomputable section
set_option maxHeartbeats 1300000
variable {I : Type} [Fintype I] {n : ℕ} {b : ℝ}

def mid (x y : I → ℝ) := (2:ℝ)⁻¹ • (y+x)
def cap (b L : ℝ) (p : Sample I n) (v : I → ℝ) := kernel b p v * exp (L*Q v)

private lemma mid_bound (hb : 0 < b) (hn : 0 < n) {f : ℝ → (I → ℝ) → ℝ}
    {L ε : ℝ} (h : ∀ v z : I → ℝ,
      ‖f (width b n) (v-width b n • z) - f 0 (v+width b n • z)‖ ≤
        ε * exp (L*Q v + 3/2*Q z))
    (p : Sample I n) (y : I → ℝ) :
    ‖kernel b p y * (f (width b n) (block b p) - f 0 y)‖ ≤
      ε * cap b L p (mid (block b p) y) := by
  let x := block b p
  let v := mid x y
  let z := (b*n) • (v-x)
  have hz : width b n • z = v-x := inv_smul_smul₀ (by positivity) _
  have hy : v+(v-x) = y := by
    ext i
    simp only [v,mid,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have he : strength b n * (Q x-Q (y-x)) + (L*Q v + 3/2*Q z) =
      strength b n * (Q x-Q (v-x)) + L*Q v := by
    have h1 : Q (y-x) = 4 * Q (v-x) := by
      rw [← hy]
      unfold Q
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply,Pi.add_apply]; ring
    have h2 : Q z = (b*n)^2 * Q (v-x) := by
      simp only [z,Q,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]
    rw [h1,h2,strength]
    ring
  have h' := h v z
  rw [hz,sub_sub_cancel,hy] at h'
  rw [norm_mul,Real.norm_of_nonneg (kernel_pos ..).le]
  refine (mul_le_mul_of_nonneg_left h' (kernel_pos ..).le).trans_eq ?_
  change uniform I n * exp (strength b n * (Q x-Q (y-x))) * _ =
    ε * (uniform I n * exp (strength b n * (Q x-Q (v-x))) * exp (L*Q v))
  have he' := congrArg exp he
  rw [exp_add,exp_add (strength b n * (Q x-Q (v-x)))] at he'
  linear_combination ε * uniform I n * he'

variable [DecidableEq I]

def discrete (b : ℝ) (n : ℕ) (f : (I → ℝ) → ℝ) :=
  coefficient I b n * ∑ p : Sample I n, exp (strength b n * Q (block b p)) * f (block b p)

private lemma integral_discrete (hb : 0 < b) (hn : 0 < n) (f : (I → ℝ) → ℝ) :
    (∫ y, ∑ p : Sample I n, kernel b p y * f (block b p)) = discrete b n f := by
  rw [integral_finsetSum _ (fun p _ => (kernel_int hb hn p).mul_const _),
    discrete,Finset.mul_sum]
  simp only [integral_mul_const,integral_kernel,mul_assoc]

private lemma cap_bound (hb : 0 < b) (hn : 0 < n) {L : ℝ} {B : (I → ℝ) → ℝ}
    (hB : Integrable B) (h : ∀ x, smooth b n x * exp (0+L*Q x) ≤ B x) :
    let G (y : I → ℝ) := ∑ p : Sample I n, cap b L p (mid (block b p) y)
    Integrable G ∧ (∫ y, G y) ≤ (2:ℝ)^Module.finrank ℝ (I → ℝ) * ∫ y, B y := by
  have hsum (v : I → ℝ) : (∑ p : Sample I n, cap b L p v) ≤ B v := by
    unfold cap
    rw [← Finset.sum_mul,kernel_sum hb hn]
    simpa only [zero_add] using h v
  have hi (p : Sample I n) : Integrable (cap b L p) := by
    have hc : Continuous (cap b L p) := (kernel_cont ..).mul (continuous_const.mul qcont).rexp
    refine hB.mono' hc.aestronglyMeasurable (ae_of_all _ fun v => ?_)
    have hp (q : Sample I n) : 0 ≤ cap b L q v := mul_nonneg (kernel_pos ..).le (exp_pos _).le
    rw [Real.norm_of_nonneg (hp p)]
    exact (Finset.single_le_sum (f := fun q => cap b L q v) (fun q _ => hp q)
      (Finset.mem_univ p)).trans (hsum v)
  have hi' (p : Sample I n) : Integrable (fun y => cap b L p (mid (block b p) y)) :=
    ((hi p).comp_smul (show (2:ℝ)⁻¹ ≠ 0 by norm_num)).comp_add_right _
  refine ⟨integrable_finsetSum _ (fun p _ => hi' p),?_⟩
  have he (p : Sample I n) : (∫ y, cap b L p (mid (block b p) y)) =
      (2:ℝ)^Module.finrank ℝ (I → ℝ) * ∫ v, cap b L p v := by
    unfold mid
    rw [integral_add_right_eq_self (fun y => cap b L p ((2:ℝ)⁻¹ • y)),
      Measure.integral_comp_inv_smul_of_nonneg volume (cap b L p) (R := 2) (hR := by norm_num),
      smul_eq_mul]
  dsimp only
  rw [integral_finsetSum _ fun p _ => hi' p]
  simp_rw [he]
  rw [← Finset.mul_sum,← integral_finsetSum _ (fun p _ => hi p)]
  exact mul_le_mul_of_nonneg_left
    (integral_mono (integrable_finsetSum _ (fun p _ => hi p)) hB hsum) (by positivity)

theorem discrete_limit (hb : 0 < b) {f : ℝ → (I → ℝ) → ℝ}
    (hf : Continuous (Function.uncurry f)) {C K : ℝ} (hK : 0 < K)
    (hg : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, ‖f t x‖ ≤ exp (C+K*Q x)) :
    Tendsto (fun n => discrete b n (f (width b n))) atTop
      (𝓝 (∫ x, exp (-(∑ i, (b*x i)^4/12)) * f 0 x)) := by
  let L := 2*K+1
  obtain ⟨B,hB,h⟩ := smooth_bound (I := I) hb 0 L (by unfold L; positivity)
  obtain ⟨B',hB',h'⟩ := smooth_bound (I := I) hb C K hK
  let M := (2:ℝ)^Module.finrank ℝ (I → ℝ) * ∫ y, B y
  have hc : Continuous (f 0) := hf.comp (continuous_const.prodMk continuous_id)
  have h0 := hg 0 ⟨le_rfl,zero_le_one⟩
  have hd : Tendsto (fun n => discrete b n (f (width b n)) -
      ∫ x, smooth b n x * f 0 x) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    let ε := δ/(|M|+1)
    have he : 0 < ε := by unfold ε; positivity
    have hm : ε*M < δ := by
      unfold ε
      rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left (le_abs_self M) hδ.le]
    filter_upwards [h,h',(width_limit hb).eventually (test_shift hf hK hg he),
      eventually_gt_atTop 0] with n hn hn' hu hn0
    obtain ⟨hi,hi'⟩ := cap_bound hb hn0 hB hn
    have hi₁ : Integrable (fun x => smooth b n x * f 0 x) := by
      refine hB'.mono' ((smooth_cont b n).mul hc).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ smooth b n x from (exp_pos _).le)]
      exact (mul_le_mul_of_nonneg_left (h0 x) (exp_pos _).le).trans (hn' x)
    have hi₂ : Integrable (fun y => ∑ p : Sample I n, kernel b p y * f (width b n) (block b p)) :=
      integrable_finsetSum _ fun p _ => (kernel_int hb hn0 p).mul_const _
    rw [dist_zero_right, ← integral_discrete hb hn0, ← integral_sub hi₂ hi₁]
    refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hi.const_mul ε) (ae_of_all _ fun y => ?_)) ?_
    · rw [← kernel_sum hb hn0,Finset.sum_mul, ← Finset.sum_sub_distrib,Finset.mul_sum]
      refine (norm_sum_le ..).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [← mul_sub]
      exact mid_bound hb hn0 hu p y
    · rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hi' he.le).trans_lt hm
  simpa only [zero_add,sub_add_cancel] using hd.add (smooth_limit hb hc hK h0)

end
end ConformalQFT.Lattice.SpinSharp
