import ConformalPhi4.WardSourceCov

/-! The joint Gaussian calculation needed at depth one. The source is
a continuous smear and the other variable is an actual point value. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace ConformalPhi4.BMS.FluctuationLaw
open Flow Flow.FC Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {K₁ ε : ℝ} {σ L : ℕ} {D : CovarianceData K₁ σ L ε} (M : FluctuationLaw D)
  {j : E3 → ℝ} (hj : Ward1.BC j)
open private limit_gaussian from ConformalPhi4.WardSourceLaw

private lemma extend_sample (S : Finset E3) (u : E3 → ℝ) (x : E3) (t : ℝ) :
    ∃ v : E3 → ℝ, (∑ z ∈ insert x S, |v z|) ≤ (∑ z ∈ S, |u z|) + |t| ∧
      ∀ ζ : Sm, sample (insert x S) v ζ = sample S u ζ + t*(ζ : E3 → ℝ) x := by
  let f := fun z => if z ∈ S then u z else 0
  let g := fun z => if z = x then t else 0
  have hf : (∑ z ∈ insert x S, |f z|) = ∑ z ∈ S, |u z| := by
    by_cases hx : x ∈ S
    · rw [insert_eq_of_mem hx]
      exact sum_congr rfl fun z hz => by simp [f,hz]
    rw [sum_insert hx,show |f x| = 0 by simp [f,hx],zero_add]
    exact sum_congr rfl fun z hz => by simp [f,hz]
  have hg : (∑ z ∈ insert x S, |g z|) = |t| := by
    rw [sum_eq_single_of_mem x (mem_insert_self _ _)]
    · simp [g]
    intro z _ hz; simp [g,hz]
  refine ⟨fun z => f z + g z,(sum_le_sum fun _ _ => abs_add_le _ _).trans_eq
    (by rw [sum_add_distrib,hf,hg]),fun ζ => ?_⟩
  simp only [sample,add_mul,sum_add_distrib]
  congr 1
  · by_cases hx : x ∈ S
    · rw [insert_eq_of_mem hx]
      exact sum_congr rfl fun z hz => by simp [f,hz]
    rw [sum_insert hx,show f x = 0 by simp [f,hx],zero_mul,zero_add]
    exact sum_congr rfl fun z hz => by simp [f,hz]
  rw [sum_eq_single_of_mem x (mem_insert_self _ _)]
  · simp [g]
  intro z _ hz; simp [g,hz]

include hj in
theorem joint_point (x : E3) (t : ℝ) :
    let Z := fun ζ : Sm => smearSource j ζ + t*(ζ : E3 → ℝ) x
    HasGaussianLaw Z M.P ∧ (∫ ζ, Z ζ ∂M.P) = 0 := by
  intro Z
  have := M.probability
  obtain ⟨S,c,hc,ht⟩ := exists_samples hj
  choose v hv he using fun n => extend_sample (S n) (c n) x t
  let B := (D.Γ : E3 → ℝ) 0 * ((∫ y, |j y|)+|t|)^2
  have h (n : ℕ) : Var[sample (insert x (S n)) (v n);M.P] ≤ B := by
    have hp := (abs_nonneg _).trans (M.kernel_bound 0 0)
    exact (M.sample_variance_le _ _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _)
        ((hv n).trans (add_le_add (hc n) le_rfl)) 2) hp)
  have hm (n : ℕ) : Measurable (sample (insert x (S n)) (v n)) :=
    Finset.measurable_sum _ fun z _ => (ev_meas_at z).const_mul _
  have ht' (ζ) : Tendsto (fun n => sample (insert x (S n)) (v n) ζ) atTop (𝓝 (Z ζ)) := by
    simp_rw [he]
    exact (ht ζ).add_const _
  have h' := limit_gaussian (μ := M.P) hm (fun n => M.sample_gaussian _ _)
    (fun n => M.sample_centered _ _) h ht'
  exact ⟨h'.1,h'.2.1⟩

end
end ConformalPhi4.BMS.FluctuationLaw
