import ConformalQFT.Laplace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Convergence of second moments from convergence of the real Laplace
transforms. Only the endpoints ±1 are needed for the uniform remainder. -/

namespace ConformalQFT.Lattice.SpinScales

open MeasureTheory Filter Topology Set ProbabilityTheory

noncomputable section

private def tail (x : ℝ) (n : ℕ) := x^(2*(n+2)) / ((2*(n+2)).factorial : ℝ)

private lemma tail_sum (x : ℝ) :
    HasSum (tail x) (Real.cosh x - (1 + x^2/2)) := by
  rw [show tail x = fun n => x^(2*(n+2)) / ((2*(n+2)).factorial : ℝ) from rfl,
    hasSum_nat_add_iff (f := fun n => x^(2*n) / ((2*n).factorial : ℝ))]
  norm_num [Finset.sum_range_succ, Nat.factorial]
  simpa only [sub_add_cancel] using Real.hasSum_cosh x

private lemma tail_nonneg (x : ℝ) (n : ℕ) : 0 ≤ tail x n := by
  rw [tail, pow_mul]
  positivity

private lemma tail_bound (x : ℝ) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    Real.cosh (t*x) - (1 + (t*x)^2/2) ≤ t^4 * Real.cosh x := by
  have h := tail_sum x
  have h' := tail_sum (t*x)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (show Real.cosh x - (1 + x^2/2) ≤ Real.cosh x by nlinarith) (by positivity : 0 ≤ t^4))
  rw [← h'.tsum_eq, ← (h.mul_left (t^4)).tsum_eq]
  refine h'.summable.tsum_le_tsum (fun n => ?_) (h.summable.mul_left _)
  rw [show tail (t*x) n = t^(2*(n+2)) * tail x n by
    rw [tail, tail, mul_pow, mul_div_assoc]]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht.1.le ht.2 (by omega))
    (tail_nonneg _ _)

private lemma quotient_bounds (x : ℝ) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    x^2 ≤ (Real.exp (t*x) + Real.exp (-t*x) - 2) / t^2 ∧
    (Real.exp (t*x) + Real.exp (-t*x) - 2) / t^2 ≤
      x^2 + t^2 * (Real.exp x + Real.exp (-x)) := by
  have ht' := sq_pos_of_pos ht.1
  have hl := (tail_sum (t*x)).nonneg (tail_nonneg _)
  have hu := tail_bound x ht
  rw [Real.cosh_eq] at hl
  rw [Real.cosh_eq, Real.cosh_eq] at hu
  rw [neg_mul, le_div_iff₀ ht', div_le_iff₀ ht']
  constructor <;> linarith only [hl, hu]

private def quotient {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (μ : Measure Ω) (t : ℝ) :=
  (mgf X μ t + mgf X μ (-t) - 2) / t^2

private lemma quotient_error {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1)
    (hm : (-1:ℝ) ∈ integrableExpSet X μ) (hp : (1:ℝ) ∈ integrableExpSet X μ) :
    dist (quotient X μ t) (∫ ω, (X ω)^2 ∂μ) ≤ t^2 * (mgf X μ 1 + mgf X μ (-1)) := by
  have hI : Icc (-1:ℝ) 1 ⊆ integrableExpSet X μ := convex_integrableExpSet.ordConnected.out hm hp
  have hs := integrable_pow_of_mem_interior_integrableExpSet
    (interior_maximal (Ioo_subset_Icc_self.trans hI) isOpen_Ioo
      (show (0:ℝ) ∈ Ioo (-1) 1 by norm_num)) 2
  have hi (u : ℝ) (hu : u ∈ Icc (-1:ℝ) 1) : Integrable (fun ω => Real.exp (u * X ω)) μ := hI hu
  have h₁ := hi t ⟨by linarith [ht.1], ht.2⟩
  have h₂ := hi (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  let Q (ω : Ω) := (Real.exp (t * X ω) + Real.exp (-t * X ω) - 2) / t^2
  have hQ : Integrable Q μ := ((h₁.add h₂).sub (integrable_const _)).div_const _
  have he : quotient X μ t = ∫ ω, Q ω ∂μ := by
    have hsum : Integrable (fun ω => Real.exp (t * X ω) + Real.exp (-t * X ω)) μ := h₁.add h₂
    unfold quotient mgf Q
    rw [integral_div, integral_sub hsum (integrable_const _), integral_add h₁ h₂]
    simp
  have ha : Integrable (fun ω => Real.exp (X ω) + Real.exp (-X ω)) μ := by
    simpa only [one_mul, neg_one_mul] using!
      (hi 1 (by norm_num)).add (hi (-1) (by norm_num))
  have hb : (∫ ω, Real.exp (X ω) + Real.exp (-X ω) ∂μ) = mgf X μ 1 + mgf X μ (-1) := by
    unfold mgf
    rw [← integral_add (hi 1 (by norm_num)) (hi (-1) (by norm_num))]
    simp
  rw [he, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr
    (integral_mono hs hQ fun ω => (quotient_bounds (X ω) ht).1)), sub_le_iff_le_add',
    ← hb, ← integral_const_mul, ← integral_add hs (ha.const_mul _)]
  exact integral_mono hQ (hs.add (ha.const_mul _)) fun ω => (quotient_bounds (X ω) ht).2

theorem second_of_laplace {ι : Type*} {l : Filter ι}
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {X : ι → Ω → ℝ} {Y : Ω' → ℝ}
    (hy : ∀ t, t ∈ integrableExpSet Y ν)
    (hi : ∀ t : ℝ, ∀ᶠ i in l, t ∈ integrableExpSet (X i) μ)
    (h : ∀ t : ℝ, Tendsto (fun i => mgf (X i) μ t) l (𝓝 (mgf Y ν t))) :
    Tendsto (fun i => ∫ ω, (X i ω)^2 ∂μ) l (𝓝 (∫ ω, (Y ω)^2 ∂ν)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let M := mgf Y ν 1 + mgf Y ν (-1) + 1
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, t^2 * M < ε/3 :=
    (show Continuous (fun t : ℝ => t^2 * M) by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (by simpa using (show 0 < ε/3 by positivity) :
        (0:ℝ)^2 * M < ε/3))
  obtain ⟨t, ht, ht'⟩ := (ht.and (show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc 0 1 from
    Ioc_mem_nhdsGT zero_lt_one)).exists
  have hq : Tendsto (fun i => quotient (X i) μ t) l (𝓝 (quotient Y ν t)) :=
    (((h t).add (h (-t))).sub_const 2).div_const _
  have hm := ((h 1).add (h (-1))).eventually_le_const (lt_add_one _)
  filter_upwards [hi (-1), hi 1, hm, Metric.tendsto_nhds.mp hq (ε/3) (by positivity)]
    with i h₁ h₂ hiM hq'
  have he₁ := (quotient_error ht' h₁ h₂).trans (mul_le_mul_of_nonneg_left hiM (sq_nonneg t))
  have he₂ := (quotient_error ht' (hy _) (hy _)).trans
    (mul_le_mul_of_nonneg_left (le_of_lt (lt_add_one _)) (sq_nonneg t))
  refine (dist_triangle4 _ (quotient (X i) μ t) (quotient Y ν t) _).trans_lt ?_
  rw [dist_comm _ (quotient (X i) μ t)]
  unfold M at ht
  linarith only [he₁, he₂, ht, hq']

end
end ConformalQFT.Lattice.SpinScales
