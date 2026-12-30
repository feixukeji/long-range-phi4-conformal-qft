import ConformalPhi4.BMSActivity
import ConformalPhi4.CellField
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-! 光滑场到逐块 Sobolev 场的限制可测。 -/

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

noncomputable section

namespace ConformalPhi4.BMS

open Flow Flow.FC Tiling

local instance (x : Blk) : MeasurableSpace (BlockL2 x) := borel _
local instance (x : Blk) : BorelSpace (BlockL2 x) := ⟨rfl⟩

private theorem dist_smoothL2 (x : Blk) (u : BlockL2 x) (φ : Sm) :
    dist (smoothL2 x φ) u = √(∫ y in cb x, ((φ : E3 → ℝ) y - u y) ^ 2) := by
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (smoothL2 x φ - u)),
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [smoothL2_ae x φ, Lp.coeFn_sub (smoothL2 x φ) u] with y hφ hsub
  simp only [hsub, Pi.sub_apply, hφ, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- 光滑函数到单块的 L² 类的限制可测。 -/
theorem smoothL2_measurable (x : Blk) : Measurable (smoothL2 x) := by
  letI : SecondCountableTopology (BlockL2 x) := Lp.SecondCountableTopology
  let S : Set (Set (BlockL2 x)) := {U | ∃ u r, U = Metric.ball u r}
  have hS : TopologicalSpace.IsTopologicalBasis S := by
    apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨u, r, rfl⟩
      exact Metric.isOpen_ball
    · intro u U hu hU
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hU u hu
      exact ⟨Metric.ball u r, ⟨u, r, rfl⟩, Metric.mem_ball_self hr, hsub⟩
  change @Measurable _ _ _ (borel _) _
  rw [hS.borel_eq_generateFrom]
  apply measurable_generateFrom
  rintro U ⟨u, r, rfl⟩
  have hm : Measurable fun q : Sm × E3 => ((q.1 : E3 → ℝ) q.2 - u q.2) ^ 2 :=
    (joint_meas.sub ((Lp.stronglyMeasurable u).measurable.comp measurable_snd)).pow_const _
  have hnorm : Measurable fun φ : Sm => dist (smoothL2 x φ) u := by
    simp only [dist_smoothL2]
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (cb x))).measurable.sqrt
  exact hnorm measurableSet_Iio

/-- 光滑场的逐块限制是可测映射。 -/
theorem restrictSmooth_measurable (σ : ℕ) (hσ : 2 ≤ σ) (X : Finset Blk) :
    Measurable (restrictSmooth σ hσ X) := by
  apply Measurable.subtype_mk
  apply (WithLp.measurable_toLp 2 _).comp
  apply measurable_pi_lambda
  intro x
  apply (WithLp.measurable_toLp 2 _).comp
  apply measurable_pi_lambda
  intro a
  exact (smoothL2_measurable x.val).comp (pa_meas a.val)

theorem activity_restrictSmooth_measurable {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}
    (K : Activity σ hσ X) :
    Measurable fun φ : Sm => K (restrictSmooth σ hσ X φ) := by
  letI (x : Blk) : SecondCountableTopology (BlockL2 x) := Lp.SecondCountableTopology
  exact K.smooth.continuous.measurable.comp (restrictSmooth_measurable σ hσ X)

/-- B0 的实值光滑限制自动满足 Fld.Bd 的可测性条件。 -/
theorem smooth_restriction_bd_of_real (P : CPar) {L j : ℕ} (hL : Odd L)
    (hσ : 2 ≤ P.σ) {X : Finset Blk} (hX : ∀ x ∈ X, x.lev = j)
    {K : Activity P.σ hσ X} {a : Sm → ℝ}
    (hreal : ∀ φ, (a φ : ℂ) = K (restrictSmooth P.σ hσ X (lv P L j φ)))
    {B : ℝ} (hB : 0 ≤ B) (hb : fieldNorm P.h P.κ K ≤ ENNReal.ofReal B) :
    (fld P L hL).Bd X a B := by
  have hctrl : Measurable (lv P L j) := scl_meas _ _
  have hc := (activity_restrictSmooth_measurable K).comp hctrl
  have he : a = fun φ => (K (restrictSmooth P.σ hσ X (lv P L j φ))).re := by
    funext φ
    exact congrArg Complex.re (hreal φ)
  have ha : Measurable a := he.symm ▸ Complex.continuous_re.measurable.comp hc
  exact smooth_restriction_bd P hL hσ hX ha hreal hB hb

end ConformalPhi4.BMS

end
