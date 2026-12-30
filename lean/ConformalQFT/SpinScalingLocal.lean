import ConformalQFT.SpinScalingAtoms
import ConformalQFT.SpinScalingMoment
import ConformalPhi4.Limit.Bounds
import ConformalPhi4.Limit.RootIntegral

/-! All translated dyadic tests are controlled by a single compact-test moment,
uniformly over all finite subsets of the lattice and all large real scales. -/

open MeasureTheory ConformalPhi4 Filter Topology
namespace ConformalQFT.Lattice.SpinScaling
open ConformalPhi4.Flow ConformalPhi4.Flow.FC.DCutoff ConformalPhi4.Limit
noncomputable section

variable {Δ Λ : ℝ} {π : State} {ν : Law}

def truncation (Δ Λ : ℝ) (E : Finset Site) (σ : Spin) : Config :=
  atoms E (fun z => Λ⁻¹ • embed z) (fun z => Λ^(Δ-3) * σ z)

lemma truncation_meas (Δ Λ : ℝ) (E : Finset Site) : Measurable (truncation Δ Λ E) := by
  refine Smear.meas_Field fun f => ?_
  change Measurable (fun σ : Spin => ∑ z ∈ E, Λ^(Δ-3) * σ z * f (Λ⁻¹ • embed z))
  exact Finset.measurable_sum _ fun z _ => (measurable_const.mul
    (show Measurable (fun σ : Spin => σ z) from measurable_pi_apply z)).mul_const _

private lemma round (hΛ : 1 ≤ Λ) (y : E3) :
    ∃ a : Site, ‖euclid y - Λ⁻¹ • embed a‖ ≤ 2 := by
  let a : Site := fun i => ⌊Λ * y i⌋
  have hpos := zero_lt_one.trans_le hΛ
  refine ⟨a, ?_⟩
  let w : E3 := fun i => (a i : ℝ)
  have hw : ‖Λ • y - w‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    change |Λ * y i - (⌊Λ * y i⌋:ℝ)| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    linarith [Int.lt_floor_add_one (Λ * y i)]
  have he : euclid y - Λ⁻¹ • embed a = Λ⁻¹ • euclid (Λ • y - w) := by
    rw [map_sub, map_smul, smul_sub, inv_smul_smul₀ hpos.ne']
    rfl
  rw [he,norm_smul_of_nonneg (by positivity),inv_mul_le_iff₀ hpos]
  exact (euclid_bound _).trans (by linarith)

private def cutoff : ContDiffBump (0:R3) := ⟨4,5,by norm_num,by norm_num⟩

private def probe : Test := cutoff.hasCompactSupport.toSchwartzMap cutoff.contDiff

private lemma probe_one {a z : Site} {y : E3} (ha : ‖euclid y - Λ⁻¹ • embed a‖ ≤ 2)
    (hz : ‖Λ⁻¹ • embed z - euclid y‖ ≤ 1) : probe (Λ⁻¹ • embed (z-a)) = 1 := by
  have he : embed (z-a) = embed z - embed a := by
    ext i
    simp [embed]
  apply cutoff.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, he, smul_sub]
  change _ ≤ (4:ℝ)
  linarith [norm_sub_le_norm_sub_add_norm_sub (Λ⁻¹ • embed z) (euclid y) (Λ⁻¹ • embed a)]

private lemma test_bound {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i : ℕ, ∀ c : ℝ, |c| ≤ (512^i)⁻¹ → BoundedTest 1 M (c • dTest i))
    (Δ : ℝ) (hΛ : 1 ≤ Λ) (i : ℕ) (y : E3) :
    ∃ a : Site, ∀ z, |Λ^(Δ-3) * ((512:ℝ)^i)⁻¹ *
        dTest i (Λ⁻¹ • embed z - euclid y)| ≤ M * (Λ^(Δ-3) * probe (Λ⁻¹ • embed (z-a))) := by
  obtain ⟨a,ha⟩ := round hΛ y
  let c := ((512:ℝ)^i)⁻¹
  have hpos := zero_lt_one.trans_le hΛ
  have hc : 0 ≤ c := by unfold c; positivity
  have htest := h i c (abs_of_nonneg hc).le
  refine ⟨a, fun z => ?_⟩
  by_cases hz : dTest i (Λ⁻¹ • embed z - euclid y) = 0
  · rw [hz, mul_zero, abs_zero]
    exact mul_nonneg hM (mul_nonneg (Real.rpow_pos_of_pos hpos _).le cutoff.nonneg)
  have hx := mem_closedBall_zero_iff.mp (dTest_support i (subset_tsupport _ hz))
  rw [probe_one ha hx, mul_one, mul_comm M, mul_assoc, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hpos _)]
  exact mul_le_mul_of_nonneg_left (htest.sup _) (Real.rpow_pos_of_pos hpos _).le

private lemma local_bound [IsProbabilityMeasure π]
    (hs : ∀ a : Site, MeasurePreserving (fun σ : Spin => fun z => σ (z+a)) π π)
    (hp : PairMoments π) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i : ℕ, ∀ c : ℝ, |c| ≤ (512^i)⁻¹ → BoundedTest 1 M (c • dTest i))
    {K : ℝ} (hΛ : 1 ≤ Λ) (hb : (∫ σ, (sampled Δ Λ probe σ)^2 ∂π) ≤ K)
    (E : Finset Site) (i : ℕ) (y : E3) :
    Integrable (fun σ => |localAt i (truncation Δ Λ E σ) y|) π ∧
      (∫ σ, |localAt i (truncation Δ Λ E σ) y| ∂π) ≤ 512^i * (1 + M^2 * K) := by
  let b (z : Site) := Λ^(Δ-3) * ((512:ℝ)^i)⁻¹ * dTest i (Λ⁻¹ • embed z - euclid y)
  obtain ⟨a,ha⟩ := test_bound hM h Δ hΛ i y
  obtain ⟨hi,h₂⟩ := compare_sample hs hp Δ (zero_lt_one.trans_le hΛ) E probe
    cutoff.hasCompactSupport a M b ha
  have hm : Measurable (sumAt E b) := Finset.measurable_sum _ fun z _ =>
    measurable_const.mul (show Measurable (fun σ : Spin => σ z) from measurable_pi_apply z)
  obtain ⟨hj,h₁⟩ := first_moment hm hi
    (h₂.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg M)))
  have he (σ) : |localAt i (truncation Δ Λ E σ) y| = 512^i * |sumAt E b σ| := by
    rw [← abs_of_pos (show (0:ℝ) < 512^i by positivity), ← abs_mul]
    congr 1
    rw [localAt, truncation, atoms_apply, sumAt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Smear.tr_apply]
    unfold b
    field_simp
  simp_rw [he]
  refine ⟨hj.const_mul _, ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h₁ (by positivity)

theorem local_uniform [IsProbabilityMeasure π]
    (hs : ∀ a : Site, MeasurePreserving (fun σ : Spin => fun z => σ (z+a)) π π)
    (hp : PairMoments π)
    (h₂ : ∀ f : Test, HasCompactSupport f →
      Tendsto (fun Λ => ∫ σ, (sampled Δ Λ f σ)^2 ∂π) atTop (𝓝 (∫ φ, (φ f)^2 ∂ν))) :
    ∃ B ≥ (0:ℝ), ∀ᶠ Λ in atTop, ∀ E : Finset Site, ∀ i : ℕ, ∀ y : E3,
      Integrable (fun σ => |localAt i (truncation Δ Λ E σ) y|) π ∧
      (∫ σ, |localAt i (truncation Δ Λ E σ) y| ∂π) ≤ 512^i * (B+B) := by
  obtain ⟨M,hM,h⟩ := dTest_bounded
  let K := (∫ φ, (φ probe)^2 ∂ν) + 1
  have hk : 0 ≤ K := add_nonneg (integral_nonneg fun _ => sq_nonneg _) zero_le_one
  let B := 1 + M^2 * K
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (h₂ probe cutoff.hasCompactSupport).eventually_le_const (lt_add_one _)] with Λ hΛ hb E i y
  obtain ⟨hi,hu⟩ := local_bound hs hp hM h hΛ hb E i y
  exact ⟨hi, hu.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hB) (by positivity))⟩

end
end ConformalQFT.Lattice.SpinScaling
