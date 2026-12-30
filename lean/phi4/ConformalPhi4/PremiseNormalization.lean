import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! 归一化傅里叶幅度的 ε 一致界。 -/

open MeasureTheory Set Filter Topology

namespace ConformalPhi4.Flow.FC

/-- 正连续剖面的 Mellin 积分在指数区间 `[0,1]` 上有一致正下界和有限上界。 -/
theorem mellin_uniform {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (h0 : 0 < f 0) (hi : IntegrableOn (fun t => (1 + t) * f t) (Ioi 0)) :
    ∃ lo hi : ℝ, 0 < lo ∧ ∀ q ∈ Icc (0 : ℝ) 1,
      lo ≤ (∫ t in Ioi (0 : ℝ), t ^ q * f t) ∧
      (∫ t in Ioi (0 : ℝ), t ^ q * f t) ≤ hi := by
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), f 0 / 2 < f t :=
    (hf.continuousAt : ContinuousAt f 0).tendsto.eventually (eventually_gt_nhds (by linarith))
  obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.1 he
  let d := min 1 (δ / 2)
  have hd0 : 0 < d := lt_min zero_lt_one (by positivity)
  have hd1 : d ≤ 1 := min_le_left _ _
  have hdδ : d < δ := (min_le_right _ _).trans_lt (by linarith)
  have hlo : 0 < f 0 / 2 * (d ^ 2 / 2) := by positivity
  refine ⟨f 0 / 2 * (d ^ 2 / 2), ∫ t in Ioi (0 : ℝ), (1 + t) * f t, hlo, ?_⟩
  intro q hq
  have hp (t : ℝ) (ht : 0 < t) : t ^ q * f t ≤ (1 + t) * f t := by
    refine mul_le_mul_of_nonneg_right ?_ (hn t)
    rcases le_total t 1 with ht1 | ht1
    · exact (Real.rpow_le_one ht.le ht1 hq.1).trans (by linarith)
    · exact ((Real.rpow_le_rpow_of_exponent_le ht1 hq.2).trans_eq (Real.rpow_one t)).trans
        (by linarith)
  have hm : IntegrableOn (fun t : ℝ => t ^ q * f t) (Ioi 0) := by
    refine hi.mono' (((Real.continuous_rpow_const hq.1).mul hf).aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (hn t))]
    exact hp t ht
  have hul : (∫ t in Ioi (0 : ℝ), t ^ q * f t) ≤ ∫ t in Ioi (0 : ℝ), (1 + t) * f t :=
    setIntegral_mono_on hm hi measurableSet_Ioi fun t ht => hp t ht
  refine ⟨?_, hul⟩
  have hsub : Ioc (0 : ℝ) d ⊆ Ioi 0 := fun t ht => ht.1
  have hlow : (∫ t in Ioc (0 : ℝ) d, (f 0 / 2) * t) = (f 0 / 2) * (d ^ 2 / 2) := by
    rw [← intervalIntegral.integral_of_le hd0.le, intervalIntegral.integral_const_mul,
      integral_id, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
  rw [← hlow]
  calc
    _ ≤ ∫ t in Ioc (0 : ℝ) d, t ^ q * f t := by
      refine setIntegral_mono_on ?_ (hm.mono_set hsub) measurableSet_Ioc ?_
      · exact (continuous_const.mul continuous_id).continuousOn.integrableOn_compact
          isCompact_Icc |>.mono_set Ioc_subset_Icc_self
      · intro t ht
        have htd : t ≤ d := ht.2
        have ht0 : 0 < t := ht.1
        have hft : f 0 / 2 ≤ f t :=
          (hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact htd.trans_lt hdδ)).le
        have htq : t ≤ t ^ q :=
          (Real.rpow_one t).symm.le.trans
            (Real.rpow_le_rpow_of_exponent_ge ht0 (htd.trans hd1) hq.2)
        rw [mul_comm (f 0 / 2) t]
        exact mul_le_mul htq hft (by linarith) (Real.rpow_nonneg ht0.le _)
    _ ≤ _ := setIntegral_mono_set hm
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht =>
        mul_nonneg (Real.rpow_nonneg ht.le _) (hn t))) hsub.eventuallyLE

end ConformalPhi4.Flow.FC
