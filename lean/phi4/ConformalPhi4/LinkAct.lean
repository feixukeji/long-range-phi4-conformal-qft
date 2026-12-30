/-
[1] 的作用量换到单位尺度；截断测度与有限区域的临界测度的对应。
-/
import ConformalPhi4.LinkLaw
import ConformalPhi4.Region
import ConformalPhi4.FDD

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace SchwartzMap

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster FourCov FracGauss Smear CutMeas

variable {D : CD} {ρ : Mollifier R3} {ℓ : ℝ} {a : ℝ} (ha : 0 < a)

/-- 换元到单位尺度。 -/
lemma int_scale {t : ℝ} (ht : 0 < t) (f : R3 → ℝ) : ∫ x, f x = t ^ 3 * ∫ y : E3, f (t • WithLp.toLp 2 y) := by
  have h1 := Measure.integral_comp_smul (volume : Measure R3) f t
  rw [show Module.finrank ℝ R3 = 3 by simp, abs_of_pos (by positivity), smul_eq_mul] at h1
  have h2 := int_R3 fun y : E3 => f (t • WithLp.toLp 2 y)
  have h3 : (fun x : R3 => f (t • WithLp.toLp 2 (WithLp.ofLp x))) = fun x => f (t • x) := rfl
  rw [← h2, h3, h1, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- **作用量。** -/
lemma action_unit (hℓ : 0 < ℓ) (χ : IRCutoff R3) {b : ℝ} (hb : 0 < b) (g m : ℝ) (φ : Field R3) :
    action D.Δ ρ χ ha b g m φ = ∫ y : E3, thb χ.toFun (b / (a * ℓ)) y *
      qf (g * (a * ℓ) ^ (3 - 4 * D.Δ)) (m * (a * ℓ) ^ (3 - 2 * D.Δ)) ((a * ℓ) ^ (2 * D.Δ) * ρ.wickConst D.Δ ha) (Xm ha D ρ ℓ φ y) := by
  have ht : 0 < a * ℓ := by positivity
  rw [action_eq, int_scale ht, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  beta_reduce
  set t := a * ℓ with htd
  set S := ρ.smear ha φ (t • WithLp.toLp 2 y) with hS
  set w := ρ.wickConst D.Δ ha with hw
  have e1 : χ.toFun (b⁻¹ • t • WithLp.toLp 2 y) = thb χ.toFun (b / t) y := by
    unfold thb; rw [smul_smul]; congr 2; field_simp
  have e2 : Xm ha D ρ ℓ φ y = t ^ D.Δ * S := rfl
  have p1 : t ^ (3 - 4 * D.Δ) * (t ^ D.Δ) ^ 4 = t ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_add ht, ← Real.rpow_natCast]; congr 1; push_cast; ring
  have p2 : t ^ (3 - 2 * D.Δ) * (t ^ D.Δ) ^ 2 = t ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_add ht, ← Real.rpow_natCast]; congr 1; push_cast; ring
  have p3 : t ^ (2 * D.Δ) = (t ^ D.Δ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; congr 1; push_cast; ring
  rw [dens, e1, e2, p3, ← hS, ← hw]
  set T := t ^ D.Δ
  set g' := t ^ (3 - 4 * D.Δ)
  set m' := t ^ (3 - 2 * D.Δ)
  unfold qf wick4 wick2
  set θ := thb χ.toFun (b / t) y
  linear_combination (-(θ * g * (S ^ 4 - 6 * w * S ^ 2 + 3 * w ^ 2))) * p1 - θ * m * (S ^ 2 - w) * p2

/-- 截断函数的轮廓。 -/
lemma prof_of (χ : IRCutoff R3) : ∃ δ DD Mx : ℝ, Prof χ.toFun δ DD Mx := by
  obtain ⟨δ, h1, h2⟩ := Metric.eventually_nhds_iff_ball.1 χ.eq_one
  obtain ⟨Mx, hMx⟩ := χ.compact.exists_bound_of_continuous χ.smooth.continuous
  obtain ⟨DD, hD⟩ := χ.compact.isBounded.subset_closedBall (0 : R3)
  refine ⟨δ, max DD 1, Mx, ⟨χ.smooth.continuous, χ.nonneg, fun x => (le_abs_self _).trans (hMx x), fun x hx => h2 x (by simpa using hx), fun x hx => ?_, h1, by positivity⟩⟩
  by_contra h
  have h3 := hD (subset_tsupport _ h)
  rw [mem_closedBall_zero_iff] at h3
  linarith [le_max_left DD 1]

section law

variable {m : Md} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]

lemma Xm_joint : Measurable (Function.uncurry (Xm ha D ρ ℓ)) := by
  have h0 : Continuous fun y : E3 => (WithLp.toLp 2 y : R3) := PiLp.continuous_toLp 2 _
  have h : Continuous fun y : E3 => (a * ℓ) • (WithLp.toLp 2 y : R3) := (continuous_const_smul (a * ℓ)).comp h0
  exact ((smear_meas ρ ha).comp (measurable_fst.prodMk (h.measurable.comp measurable_snd))).const_mul _

lemma obs_meas1 {F : E3 → ℝ → V} (hF : Continuous (Function.uncurry F)) : Measurable fun φ => ∫ y, F y (Xm ha D ρ ℓ φ y) := by
  have h1 : Measurable fun q : Field R3 × E3 => F q.2 (Xm ha D ρ ℓ q.1 q.2) := hF.measurable.comp (measurable_snd.prodMk (Xm_joint ha))
  exact h1.stronglyMeasurable.integral_prod_right'.measurable

lemma obs_meas2 {F : E3 → ℝ → V} (hF : Continuous (Function.uncurry F)) : Measurable fun φ : Sm => ∫ y, F y ((φ : E3 → ℝ) y) := by
  have h1 : Measurable fun q : Sm × E3 => F q.2 ((q.1 : E3 → ℝ) q.2) := hF.measurable.comp (measurable_snd.prodMk joint_meas)
  exact h1.stronglyMeasurable.integral_prod_right'.measurable

/-- 积分型泛函的分布相同。 -/
theorem obs_law (hD : m.s.D = D) (hρ : RhoOf D ρ ℓ) (hℓ : 0 < ℓ) (hr : Rad (D.g : E3 → ℝ)) (hn : D.Nrm) {μ : Measure (Field R3)} (hμ : IsFractionalGaussian D.Δ μ)
    {F : E3 → ℝ → V} (hF : Continuous (Function.uncurry F)) {K : Set E3} (hK : IsCompact K) (hFK : ∀ x, x ∉ K → ∀ t, F x t = 0) (hKR : ∀ x ∈ K, ‖x‖ < m.Rg) :
    μ.map (fun φ => ∫ y, F y (Xm ha D ρ ℓ φ y)) = m.P.map (fun u => ∫ y, F y ((m.φ u : E3 → ℝ) y)) := by
  have := hμ.1
  have m1 := obs_meas1 ha (D := D) (ρ := ρ) (ℓ := ℓ) hF
  have m2 := (obs_meas2 hF).comp m.φ_meas
  have p1 := Measure.isProbabilityMeasure_map (μ := μ) m1.aemeasurable
  have p2 := Measure.isProbabilityMeasure_map (μ := m.P) m2.aemeasurable
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun G => ?_
  rw [integral_map m1.aemeasurable G.continuous.aestronglyMeasurable]
  refine Eq.trans ?_ (integral_map m2.aemeasurable G.continuous.aestronglyMeasurable).symm
  exact FDD.expect_eq (ν := volume) hF hK hFK (P := μ) (Q := m.P) (X := Xm ha D ρ ℓ) (Y := fun u => (m.φ u : E3 → ℝ)) (Xm_cont ha) (fun u => sm_cont _) (Xm_meas ha)
    (fun x => (meas_iff.1 m.φ_meas) x) (fun S hS => law_eq ha hD hρ hℓ hr hn hμ S fun y hy => hKR y (hS y hy)) G.continuous (C := ‖G‖) fun z => G.norm_coe_le_norm z

end law

end FC

end Flow

end ConformalPhi4
