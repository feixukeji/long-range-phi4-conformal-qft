import ConformalPhi4.WardSourceFinite

/-! 紧支试验函数外源的有限点逼近。 -/

open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.BMS.FluctuationLaw
open Flow Flow.FC Classical
open Ward1 (BC)
noncomputable section

def smearSource (j : E3 → ℝ) (ζ : Sm) := ∫ x, j x * (ζ : E3 → ℝ) x

def fiberSource (s : SimpleFunc E3 E3) (j : E3 → ℝ) (x : E3) :=
  ∫ y, if s y = x then j y else 0

variable {j : E3 → ℝ}

lemma fiber_integrable (hj : BC j) (s : SimpleFunc E3 E3) (x : E3) :
    Integrable (fun y => if s y = x then j y else 0) volume := by
  refine (hj.integrable.indicator (show MeasurableSet {y | s y = x} from
    measurableSet_eq_fun s.measurable measurable_const)).congr (ae_of_all _ fun y => ?_)
  simp [Set.indicator]

theorem fiberSource_le (hj : BC j) (s : SimpleFunc E3 E3) :
    ∑ x ∈ s.range, |fiberSource s j x| ≤ ∫ y, |j y| := by
  unfold fiberSource
  refine le_trans (sum_le_sum fun x _ => abs_integral_le_integral_abs) ?_
  rw [← integral_finsetSum s.range fun x _ => (fiber_integrable hj s x).abs]
  refine le_of_eq (integral_congr_ae (ae_of_all _ fun y => ?_))
  simp only [apply_ite abs, abs_zero]
  simp [s.mem_range_self]

theorem sample_fiber (hj : BC j) (s : SimpleFunc E3 E3) (ζ : Sm) :
    sample s.range (fiberSource s j) ζ = ∫ y, j y * (ζ : E3 → ℝ) (s y) := by
  unfold sample fiberSource
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum s.range fun x _ => (fiber_integrable hj s x).mul_const _]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp [ite_mul,s.mem_range_self]

/-- 逼近序列不依赖 ζ。在任意固定光滑场上由紧集上有界支配。 -/
theorem exists_samples (hj : BC j) :
    ∃ (S : ℕ → Finset E3) (c : ℕ → E3 → ℝ),
      (∀ n, ∑ x ∈ S n, |c n x| ≤ ∫ y, |j y|) ∧
      ∀ ζ, Tendsto (fun n => sample (S n) (c n) ζ) atTop (𝓝 (smearSource j ζ)) := by
  obtain ⟨R,hR⟩ := hj.supp
  let r := max R 0
  have hr : 0 ≤ r := le_max_right _ _
  have hs : StronglyMeasurable (fun y : E3 => y) := continuous_id.stronglyMeasurable
  let s := hs.approxBounded r
  refine ⟨fun n => (s n).range, fun n => fiberSource (s n) j,fun n => fiberSource_le hj _,fun ζ => ?_⟩
  simp_rw [sample_fiber hj]
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:E3) r).exists_bound_of_continuousOn (sm_cont ζ).continuousOn
  refine tendsto_integral_of_dominated_convergence (fun y => |j y| * B)
    (fun n => (hj.meas.mul ((sm_cont ζ).measurable.comp (s n).measurable)).aestronglyMeasurable)
    (hj.integrable.abs.mul_const B) (fun n => ae_of_all _ fun y => ?_) (ae_of_all _ fun y => ?_)
  · rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hB _ (by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact hs.norm_approxBounded_le hr n y)) (abs_nonneg _)
  · by_cases hy : ‖y‖ ≤ r
    · exact tendsto_const_nhds.mul (((sm_cont ζ).tendsto y).comp (hs.tendsto_approxBounded_of_norm_le hy))
    · simp [hR y ((le_max_left _ _).trans_lt (lt_of_not_ge hy))]

end
end ConformalPhi4.BMS.FluctuationLaw
