import ConformalPhi4.Limit.RootRead

open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling
variable {R Δ : ℝ} {L : ℕ} {f : Test} {j : E3 → ℝ}

lemma source_support (hL : 1 ≤ L) (Δ : ℝ) (hr : ∀ x, j x ≠ 0 → ‖x‖ ≤ R) (i : ℕ) :
    ∀ x, sourceAt L Δ j i x ≠ 0 → ‖x‖ ≤ R := by
  induction i with
  | zero => exact hr
  | succ i ih =>
    intro x hx
    rw [sourceAt_succ,nextSource] at hx
    have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hL
    have ht := ih _ (right_ne_zero_of_mul hx)
    rw [norm_smul,Real.norm_of_nonneg (zero_le_one.trans hl)] at ht
    exact (le_mul_of_one_le_left (norm_nonneg _) hl).trans ht

lemma rootDir_value (D : DCutoff) (x z : E3) :
    |(rootDir D (euclid z) : E3 → ℝ) x| ≤ 1 := by
  let b := Volume.block 0 (nearest (euclid x))
  have ht := le_C2 (rootDir D (euclid z)) (α := 0) (a := b.pos) (by simp)
    (mem_cube.mpr (fun i => nearest_bound (euclid x) i) : x ∈ cube b.pos)
  rw [pa_zero] at ht
  exact ht.trans ((root_direction D _ b rfl).trans (by split <;> norm_num))

lemma rootDir_support (D : DCutoff) {x z : E3}
    (h : (rootDir D (euclid z) : E3 → ℝ) x ≠ 0) : ‖x-z‖ ≤ 1/2 := by
  have hm : (rootSm D (euclid z) : E3 → ℝ) x ≠ 0 := right_ne_zero_of_mul h
  rw [rootSm_eval,← map_sub] at hm
  exact (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)).mpr fun i =>
    (PiLp.norm_apply_le (euclid (x-z)) i).trans (le_of_not_gt fun h' => hm (D.support _ h'))

def rootSource (D : DCutoff) (L : ℕ) (Δ : ℝ) (f : Test) (m : ℕ) (z : E3) :=
  BMS.FluctuationLaw.smearSource (sourceAt L Δ (f ∘ euclid) m) (rootDir D (euclid z))

theorem rootSource_bound (D : DCutoff) (hL : 1 ≤ L) (Δ : ℝ)
    (hf : tsupport f ⊆ Metric.closedBall 0 R) (m : ℕ) (z : E3) :
    |rootSource D L Δ f m z| ≤ ((2:ℝ)^(R+1) * mass (f ∘ euclid)) *
      Abstract.shell L Δ ^ m * spaceWeight z := by
  have hc : HasCompactSupport f :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hf
  have hj : Ward1.BC (sourceAt L Δ (f ∘ euclid) m) := by
    induction m with
    | zero => exact Ward1.BC.ofCont (sm_cont (raw f)) (raw_compact hc)
    | succ i ih =>
      rw [sourceAt_succ]
      exact nextSource_BC (by exact_mod_cast hL : 0 < (L:ℝ)) _ ih
  have hp : 0 ≤ mass (f ∘ euclid) := integral_nonneg fun _ => abs_nonneg _
  have hr (x : E3) (hx : (f ∘ euclid) x ≠ 0) : ‖x‖ ≤ R := by
    have h := Metric.mem_closedBall.mp (hf (subset_tsupport f (a := euclid x) hx))
    rw [dist_zero_right] at h
    exact ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      (fun i => PiLp.norm_apply_le (euclid x) i)).trans h
  by_cases hz : ‖z‖ ≤ R+1
  · have hv : 1 ≤ (2:ℝ)^(R+1) * spaceWeight z := by
      rw [spaceWeight,← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      exact Real.one_le_rpow (by norm_num) (by linarith)
    refine le_trans (b := mass (sourceAt L Δ (f ∘ euclid) m)) ?_ ?_
    · rw [rootSource,BMS.FluctuationLaw.smearSource,← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le hj.integrable.abs (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (rootDir_value D _ _)
    rw [sourceAt_mass hL,Abstract.shell]
    exact (le_mul_of_one_le_left (by positivity) hv).trans_eq (by ring)
  have he : rootSource D L Δ f m z = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards with x
    by_cases h : sourceAt L Δ (f ∘ euclid) m x = 0
    · exact mul_eq_zero_of_left h _
    refine mul_eq_zero_of_right _ (by_contra fun h' => hz ?_)
    have h1 := rootDir_support D (z := z) (x := x) h'
    rw [norm_sub_rev] at h1
    linarith [norm_sub_norm_le z x,source_support hL Δ hr m x h]
  rw [he,abs_zero,Abstract.shell,spaceWeight]; positivity

lemma weight_integrable : Integrable (fun z : E3 => (1+‖z‖) * spaceWeight z) := by
  let c := Real.log 2 / 5
  have hc : 0 < c := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hu : c ≤ 1 := by unfold c; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hw : Continuous (fun z : E3 => (1+‖z‖) * spaceWeight z) := by unfold spaceWeight; fun_prop (disch := norm_num)
  refine (wt4_int.const_mul ((c^5)⁻¹)).mono' hw.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  have ht : c * (1+‖z‖) ≤ Real.exp (c*‖z‖) := by linarith [Real.add_one_le_exp (c*‖z‖)]
  have h := pow_le_pow_left₀ (by positivity) ht 5
  rw [mul_pow,← Real.exp_nat_mul,show ((5:ℕ):ℝ) * (c*‖z‖) = Real.log 2 * ‖z‖ by
    unfold c; push_cast; ring] at h
  have := spaceWeight_pos z
  rw [Real.norm_of_nonneg (by positivity),spaceWeight,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),wt4,Real.rpow_neg (by positivity),Real.rpow_ofNat]
  field_simp
  rw [mul_comm (Real.log 2)] at h
  linarith only [h]

end
end ConformalPhi4.Limit
