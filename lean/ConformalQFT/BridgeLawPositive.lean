import ConformalQFT.BridgeLawBoxes

/-! Positivity of the periodic kernel from the covariance of sums of
translates of the whole-space field, divided by the number of cells. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory ProbabilityTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open DCutoff (move images)
open scoped InnerProductSpace ContDiff
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

variable {K ε r : ℝ} {L : ℕ} {d : CovarianceData K 6 L ε}

lemma compact_kernel (d : CovarianceData K 6 L ε) : HasCompactSupport (d.Γ : E3 → ℝ) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0:E3) (L:ℝ)) fun x hx => d.support x ?_
  rw [Metric.mem_closedBall,dist_zero_right,not_le] at hx
  exact hx.le.trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    PiLp.norm_apply_le (DCutoff.euclid x) i)

def summed (d : CovarianceData K 6 L ε) (r : ℝ) : E3 → ℝ := images r (d.Γ : E3 → ℝ)

lemma summed_smooth (d : CovarianceData K 6 L ε) (hr : 0 < r) :
    ContDiff ℝ ∞ (summed d r) := DCutoff.images_smooth hr _ (compact_kernel d)

variable (M : FluctuationLaw d)

def sample (M : FluctuationLaw d) (x : E3) : Lp ℝ 2 M.P :=
  (M.gaussian.hasGaussianLaw_eval x).memLp_two.toLp _

lemma sample_inner (x y : E3) :
    ⟪sample M x,sample M y⟫_ℝ = (d.Γ : E3 → ℝ) (x-y) := by
  rw [L2.inner_def,← M.covariance x y]
  refine integral_congr_ae ?_
  filter_upwards [(M.gaussian.hasGaussianLaw_eval x).memLp_two.coeFn_toLp,
    (M.gaussian.hasGaussianLaw_eval y).memLp_two.coeFn_toLp] with φ hx hy
  rw [sample,sample,Real.inner_apply,hx,hy]

def cellSum (M : FluctuationLaw d) (r : ℝ) (n : ℕ) (x : E3) : Lp ℝ 2 M.P :=
  ∑ z ∈ box 0 n, sample M (x + move r z)

lemma cell_limit (hr : 0 < r) (x y : E3) :
    Tendsto (fun n => ⟪cellSum M r n x,cellSum M r n y⟫_ℝ / (box 0 n).card)
      atTop (𝓝 (summed d r (x-y))) := by
  obtain ⟨S,hS⟩ := DCutoff.finite_images hr (compact_kernel d) (x-y)
  let f := fun z => (d.Γ : E3 → ℝ) (x-y+move r z)
  have he (z w : Volume.Grid) : x+move r z - (y+move r w) = x-y+move r (z-w) := by
    have hm : move r (z-w) + move r w = move r z := by
      rw [← DCutoff.move_add,sub_add_cancel]
    rw [← sub_eq_iff_eq_add.mpr hm.symm]
    abel
  refine (pair_limit f (S := S) fun z h => hS z h _ (Metric.mem_ball_self zero_lt_one)).congr
    (fun n => ?_)
  simp only [cellSum,inner_sum,sum_inner,sample_inner,he,f]

include M in
lemma summed_symm (hr : 0 < r) (x y : E3) : summed d r (x-y) = summed d r (y-x) :=
  tendsto_nhds_unique (cell_limit M hr x y) ((cell_limit M hr y x).congr
    fun _ => congrArg (· / _) (real_inner_comm _ _))

include M in
theorem summed_positive (hr : 0 < r) (s : Finset E3) (b : E3 → ℝ) :
    0 ≤ ∑ x ∈ s, ∑ y ∈ s, b x * b y * summed d r (x-y) := by
  have ht := tendsto_finsetSum s fun x _ => tendsto_finsetSum s fun y _ =>
    (cell_limit M hr x y).const_mul (b x * b y)
  refine ge_of_tendsto' ht fun n => ?_
  let v := ∑ x ∈ s, b x • cellSum M r n x
  have hp : 0 ≤ ⟪v,v⟫_ℝ / (box 0 n).card :=
    div_nonneg real_inner_self_nonneg (by positivity)
  unfold v at hp
  rw [sum_inner] at hp
  simp only [inner_sum,real_inner_smul_left,real_inner_smul_right,Finset.sum_div,mul_div_assoc] at hp
  exact hp.trans_eq (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)

end
end ConformalQFT.Lattice.Bridge
