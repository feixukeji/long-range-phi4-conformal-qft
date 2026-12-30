import ConformalQFT.MaximumNets

/-! Even moments of the starting value and the increments of the chain. -/

namespace ConformalQFT.Sample.Chaining
open ConformalPhi4 MeasureTheory ProbabilityTheory
open private Process.moment Process.moment_nonneg Process.moment_scale from ConformalQFT.ProcessMoments
noncomputable section

variable {μ : Measure Sample} [IsProbabilityMeasure μ] {K : R3 → ℝ} {B : ℝ}

/-- The characteristic function identifies a nonnegative variance, even if
the quadratic expression was initially given just as a real number. -/
private lemma moment_of_char (Y : Sample → ℝ) (hm : Measurable Y) {v D : ℝ} (hv : v ≤ D)
    (h : ∀ t : ℝ, (∫ ω, phase (t * Y ω) ∂μ) = Complex.exp ((-(v * t^2) / 2 : ℝ) : ℂ))
    (m : ℕ) :
    Integrable (fun ω => ‖Y ω‖^(2*m)) μ ∧
      (∫ ω, ‖Y ω‖^(2*m) ∂μ) ≤ D ^ m * Process.moment m := by
  have := Measure.isProbabilityMeasure_map (μ := μ) hm.aemeasurable
  have hc (t : ℝ) : charFun (μ.map Y) t = Complex.exp ((-(v * t^2) / 2 : ℝ) : ℂ) := by
    rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]
    simpa only [phase, Complex.ofReal_mul] using h t
  have hv₀ : 0 ≤ v := by
    have hn := norm_charFun_le_one (μ := μ.map Y) (1 : ℝ)
    rw [hc, Complex.norm_exp, Complex.ofReal_re, Real.exp_le_one_iff, one_pow, mul_one] at hn
    linarith
  have hl : μ.map Y = gaussianReal 0 v.toNNReal := by
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [hc, charFun_gaussianReal, Real.coe_toNNReal _ hv₀]
    simp [neg_div]
  have hi : Integrable (fun z : ℝ => ‖z‖^(2*m)) (μ.map Y) := by
    rw [hl]
    exact (memLp_id_gaussianReal' _ (by finiteness)).integrable_norm_pow'
  refine ⟨hi.comp_measurable hm, ?_⟩
  rw [← integral_map hm.aemeasurable hi.aestronglyMeasurable, hl, Process.moment_scale,
    Real.coe_toNNReal _ hv₀]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv₀ hv _) (Process.moment_nonneg m)

lemma starting_moment (g : GaussianCoordinates μ obs (fun x y => K (x-y)))
    (h₀ : K 0 ≤ B) (y : R3) (m : ℕ) :
    Integrable (fun ω : Sample => 1 + ‖ω y‖^(2*m)) μ ∧
      (∫ ω : Sample, 1 + ‖ω y‖^(2*m) ∂μ) ≤ 1 + B ^ m * Process.moment m := by
  have h (t : ℝ) : (∫ ω, phase (t * ω y) ∂μ) =
      Complex.exp ((-(K 0 * t^2) / 2 : ℝ) : ℂ) := by
    have h' := g 1 (fun _ => y) (fun _ => t)
    simpa [obs, sq, mul_comm (K 0), mul_assoc] using h'
  obtain ⟨hi, he⟩ := moment_of_char (fun ω => ω y) (measurable_obs y) h₀ h m
  refine ⟨(integrable_const _).add hi, ?_⟩
  rw [integral_add (integrable_const _) hi, integral_const, probReal_univ, one_smul]
  exact add_le_add_right he _

omit [IsProbabilityMeasure μ] in
/-- The variance uses both orientations of the difference. No separate
symmetry assumption on the kernel is needed. -/
private lemma difference_char (g : GaussianCoordinates μ obs (fun x y => K (x-y)))
    (u v : R3) (t : ℝ) :
    (∫ ω, phase (t * (ω u - ω v)) ∂μ) =
      Complex.exp ((-(((K 0 - K (u-v)) + (K 0 - K (v-u))) * t^2) / 2 : ℝ) : ℂ) := by
  have h := g 2 ![u,v] ![t,-t]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, obs, sub_self,
    neg_mul, ← sub_eq_add_neg, ← mul_sub] at h
  rw [h]
  congr 1
  push_cast
  ring

def rate := (1/2 : ℝ) ^ (1/4 : ℝ)

lemma rate_pos : 0 < rate := by unfold rate; positivity

lemma rate_lt_one : rate < 1 :=
  Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)

def scale (B : ℝ) := 2 * B * (2 : ℝ) ^ (1/4 : ℝ)

lemma scale_pos (hB : 0 < B) : 0 < scale B := by unfold scale; positivity

private lemma cost_moment (g : GaussianCoordinates μ obs (fun x y => K (x-y)))
    (hB : 0 < B) (hb : ∀ z, K 0 - K z ≤ B * ‖z‖^(1/4 : ℝ))
    (x : R3) {r : ℝ} (hr : 0 < r) (m n : ℕ) (e : R3 × R3)
    (he : dist e.1 e.2 ≤ 2 * (1/2 : ℝ)^n) :
    Integrable (cost x r m n e) μ ∧
    (∫ ω, cost x r m n e ω ∂μ) ≤
      scale B ^ m * Process.moment m * ((rate / r ^ 2) ^ m) ^ n := by
  let u := x + e.1
  let v := x + e.2
  have huv : dist u v ≤ 2 * (1/2 : ℝ)^n := (dist_add_left _ _ _).trans_le he
  have hvar : (K 0 - K (u-v)) + (K 0 - K (v-u)) ≤ scale B * rate ^ n := by
    refine (add_le_add (hb _) (hb _)).trans ?_
    rw [norm_sub_rev v u, ← dist_eq_norm, ← two_mul]
    calc
      _ ≤ 2 * (B * (2 * (1/2 : ℝ)^n)^(1/4 : ℝ)) := by gcongr
      _ = _ := by
        unfold scale rate
        rw [Real.mul_rpow (by norm_num) (by positivity), Real.rpow_pow_comm (by norm_num)]
        ring
  obtain ⟨hi, hle⟩ := moment_of_char (fun ω => ω u - ω v)
    ((measurable_obs u).sub (measurable_obs v)) hvar (difference_char g u v) m
  unfold cost
  simp_rw [dist_eq_norm, div_pow]
  refine ⟨hi.div_const _, ?_⟩
  rw [integral_div]
  refine (div_le_div_of_nonneg_right hle (by positivity : 0 ≤ (r^n)^(2*m))).trans ?_
  rw [mul_pow, pow_mul (r ^ n), pow_right_comm r n 2, pow_right_comm rate n m,
    pow_right_comm (r ^ 2) n m]
  exact le_of_eq (by ring)

lemma level_moment (g : GaussianCoordinates μ obs (fun x y => K (x-y)))
    (hB : 0 < B) (hb : ∀ z, K 0 - K z ≤ B * ‖z‖^(1/4 : ℝ))
    {N : ℕ} {s : ℕ → Finset R3} (hs : ∀ n, (s n).card ≤ N ^ n)
    (x : R3) {r : ℝ} (hr : 0 < r) (m n : ℕ) :
    Integrable (level s x r m n) μ ∧
    (∫ ω, level s x r m n ω ∂μ) ≤
      (N * scale B ^ m * Process.moment m) * ((N : ℝ)^2 * (rate / r^2)^m)^n := by
  have h (e) (he : e ∈ edges s n) :=
    cost_moment g hB hb x hr m n e (Finset.mem_filter.mp he).2
  unfold level
  refine ⟨integrable_finsetSum _ fun e he => (h e he).1, ?_⟩
  rw [integral_finsetSum _ fun e he => (h e he).1]
  refine (Finset.sum_le_card_nsmul _ _ _ fun e he => (h e he).2).trans ?_
  have hc : ((edges s n).card : ℝ) ≤ (N : ℝ)^n * (N : ℝ)^(n+1) := by
    have hc' : (edges s n).card ≤ N^n * N^(n+1) := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_product]
      exact Nat.mul_le_mul (hs n) (hs (n+1))
    exact_mod_cast hc'
  rw [nsmul_eq_mul]
  have := Process.moment_nonneg m
  have := rate_pos
  have := scale_pos hB
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
  rw [pow_succ, mul_pow, pow_right_comm (N : ℝ) 2 n]
  exact le_of_eq (by ring)

end
end ConformalQFT.Sample.Chaining
