import ConformalQFT.KernelRP
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.Pi

/-! Approximate point insertions by local monomials with nonnegative tests of
integral one. The reflected and unreflected lists stay on opposite sides. -/

open MeasureTheory ConformalPhi4 Filter Topology
open scoped ComplexConjugate
namespace ConformalQFT.PointRP
open KernelRP
noncomputable section

variable {n m : ℕ}

private def bump (r : ℕ) (x : R3) (hx : 0 < x 0) : ContDiffBump x :=
  let ρ := min (radius r) (x 0 / 2)
  have hρ : 0 < ρ := lt_min (radius_pos _) (half_pos hx)
  ⟨ρ/2, ρ, half_pos hρ, half_lt_self hρ⟩

private def localBump (r : ℕ) (x : R3) (hx : 0 < x 0) : SideTest := by
  let b := bump r x hx
  have hc := b.hasCompactSupport_normed (μ := volume)
  refine ⟨hc.toSchwartzMap b.contDiff_normed, hc, fun y hy => (Plane.time_side y).mpr ?_⟩
  change y ∈ tsupport (b.normed volume) at hy
  rw [b.tsupport_normed_eq, Metric.mem_closedBall] at hy
  have ht : dist (y 0) (x 0) ≤ x 0 / 2 :=
    (PiLp.dist_apply_le y x 0).trans (hy.trans (min_le_right _ _))
  rw [Real.dist_eq] at ht
  linarith [(abs_le.mp ht).1]

def tests (x : Tuples n) (ht : positiveTimes x) (r : ℕ) (i : Fin n) : SideTest :=
  localBump r (x i) (ht i)

private lemma mass (x : Tuples n) (ht : positiveTimes x) (r : ℕ) :
    ∫ z, tensor (tests x ht r) z = 1 := by
  unfold tensor
  rw [integral_fintype_prod_volume_eq_prod (fun i => ⇑(tests x ht r i).val)]
  exact Finset.prod_eq_one fun i _ => (bump r (x i) (ht i)).integral_normed

private lemma tensor_int (x : Tuples n) (ht : positiveTimes x) (r : ℕ) :
    Integrable (tensor (tests x ht r)) :=
  Integrable.fintype_prod (μ := fun _ => volume) (f := fun i => ⇑(tests x ht r i).val)
    fun i => (tests x ht r i).val.integrable

private lemma tensor_nonneg (x : Tuples n) (ht : positiveTimes x) (r : ℕ) (z : Tuples n) :
    0 ≤ tensor (tests x ht r) z :=
  Finset.prod_nonneg (s := Finset.univ) fun i _ =>
    (bump r (x i) (ht i)).nonneg_normed (μ := volume) (z i)

private lemma near (x : Tuples n) (ht : positiveTimes x) (r : ℕ) (z : Tuples n)
    (hz : tensor (tests x ht r) z ≠ 0) : dist z x ≤ radius r := by
  refine (dist_pi_le_iff (radius_pos r).le).mpr fun i => ?_
  have hi : z i ∈ Function.support ((bump r (x i) (ht i)).normed volume) :=
    Finset.prod_ne_zero_iff.mp (show ∏ j, (tests x ht r j).val (z j) ≠ 0 from hz) i
      (Finset.mem_univ i)
  rw [ContDiffBump.support_normed_eq, Metric.mem_ball] at hi
  exact hi.le.trans (min_le_left _ _)

private lemma glue_continuous : Continuous (glue (n := n) (m := m)) := by
  have hc : Continuous timePlane.θ := timePlane.linear.continuous.add continuous_const
  have h : Continuous (fun z : Tuples n × Tuples m => timePlane.θ ∘ z.1) :=
    continuous_pi fun i => hc.comp ((continuous_apply i).comp continuous_fst)
  exact (Fin.continuous_append n m).comp (h.prodMk continuous_snd)

private lemma glue_conf {x : Tuples n} {y : Tuples m}
    (hx : x ∈ Conf (Fin n) R3) (hy : y ∈ Conf (Fin m) R3)
    (ht : positiveTimes x) (hu : positiveTimes y) :
    glue (x,y) ∈ Conf (Fin (n+m)) R3 := by
  refine Fin.append_injective_iff.mpr ⟨timePlane.involutive.injective.comp hx, hy, ?_⟩
  intro i j he
  have he' : timePlane.θ (x i) = y j := he
  have h0 : timePlane.θ (x i) 0 = -(x i 0) := by
    simp [Plane.theta_apply, timePlane, EuclideanSpace.inner_single_left]
    ring
  rw [he'] at h0
  linarith [ht i, hu j]

private lemma local_average {X : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    (w : ℕ → X → ℝ) (hw : ∀ r, Integrable (w r) μ) (hn : ∀ r z, 0 ≤ w r z)
    (hm : ∀ r, ∫ z, w r z ∂μ = 1) (x : X)
    (hs : ∀ r z, w r z ≠ 0 → dist z x ≤ radius r)
    (F : X → ℂ) (hc : ContinuousAt F x)
    (hi : ∀ r, Integrable (fun z => (w r z : ℂ) * F z) μ) :
    Tendsto (fun r => ∫ z, (w r z : ℂ) * F z ∂μ) atTop (𝓝 (F x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hc (ε/2) (half_pos hε)
  filter_upwards [radius_limit.eventually (gt_mem_nhds hδ)] with r hr
  have hconst : ∫ z, (w r z : ℂ) * F x ∂μ = F x := by
    rw [integral_mul_const, integral_complex_ofReal, hm, Complex.ofReal_one, one_mul]
  have hi' : Integrable (fun z => (w r z : ℂ) * F x) μ := (hw r).ofReal.mul_const (F x)
  rw [dist_eq_norm, ← hconst, ← integral_sub (hi r) hi']
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le ((hw r).mul_const (ε/2)) ?_) ?_
  · refine ae_of_all _ fun z => ?_
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hn _ _)]
    by_cases hz : w r z = 0
    · simp [hz]
    exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact (hd
      ((hs r z hz).trans_lt hr)).le) (hn _ _)
  · rw [integral_mul_const, hm, one_mul]
    exact half_lt_self hε

/-- Entrywise convergence of reflected products, also for the empty tuple. -/
theorem pair_limit {ν : Law} {S : Moments} (hs : HasPointwiseCorrelations ν S)
    {x : Tuples n} {y : Tuples m} (hx : x ∈ Conf (Fin n) R3) (hy : y ∈ Conf (Fin m) R3)
    (ht : positiveTimes x) (hu : positiveTimes y) :
    Tendsto (fun r => form ν timePlane.reflect (monomial (tests x ht r)) (monomial (tests y hu r)))
      atTop (𝓝 (S (n+m) (glue (x,y)) : ℂ)) := by
  let w (r : ℕ) (z : Tuples n × Tuples m) := tensor (tests x ht r) z.1 * tensor (tests y hu r) z.2
  let F (z : Tuples n × Tuples m) : ℂ := S (n+m) (glue z)
  have hc : ContinuousAt F (x,y) := Complex.continuous_ofReal.continuousAt.comp
    (((hs.cont (n+m)).continuousAt (isOpen_conf.mem_nhds (glue_conf hx hy ht hu))).comp
      glue_continuous.continuousAt)
  have hw (r) : Integrable (w r) :=
    (tensor_int x ht r).mul_prod (tensor_int y hu r)
  have hm (r) : ∫ z, w r z = 1 := by
    change (∫ z, tensor (tests x ht r) z.1 * tensor (tests y hu r) z.2 ∂volume.prod volume) = _
    rw [integral_prod_mul, mass, mass, one_mul]
  have hn (r z) : 0 ≤ w r z :=
    mul_nonneg (tensor_nonneg _ _ _ _) (tensor_nonneg _ _ _ _)
  have hnear (r z) (hz : w r z ≠ 0) : dist z (x,y) ≤ radius r := by
    rw [Prod.dist_eq]
    exact max_le (near x ht r z.1 (left_ne_zero_of_mul hz))
      (near y hu r z.2 (right_ne_zero_of_mul hz))
  have hp (r) := monomial_pair hs (tests x ht r) (tests y hu r)
  have he (r) : integrand S (ctensor (tests x ht r)) (ctensor (tests y hu r)) =
      fun z => (w r z : ℂ) * F z := by
    funext z
    simp only [integrand, ctensor, w, F, Complex.conj_ofReal, Complex.ofReal_mul]
  have hi (r) : Integrable (fun z => (w r z : ℂ) * F z) := he r ▸ (hp r).1
  refine (local_average w hw hn hm (x,y) hnear F hc hi).congr fun r => ?_
  rw [(hp r).2, he]

end
end ConformalQFT.PointRP
