import ConformalQFT.WightmanSeveral
import ConformalQFT.WightmanMeasure

/-! Convergence and composition on finite-dimensional complex domains.
In particular the closed-tube semigroup acts analytically on the open
tube, even when applied to an analytic family of vectors. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
namespace ConformalQFT.Spacetime.Wick
open Spectral
noncomputable section
set_option maxHeartbeats 1300000
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set E} {x : E} {ι : Type} {l : Filter ι} [l.NeBot]

lemma analytic_of_diff {f : E → F} (ho : IsOpen U) (h : DifferentiableOn ℂ f U) :
    AnalyticOnNhd ℂ f U := by
  refine analytic_of_lines ho ⟨h.continuousOn,fun y hy v => ?_⟩
  have h₁ : DifferentiableAt ℂ f (y+(0:ℂ) • v) := by
    simpa using h.differentiableAt (ho.mem_nhds hy)
  exact h₁.comp (f := fun t : ℂ => y+t • v) _ (by fun_prop)

lemma bounded_limit {f : ι → E → F} {g : E → F} {C : ℝ}
    (ho : IsOpen U) (hd : ∀ i, DifferentiableOn ℂ (f i) U)
    (hb : ∀ i y, y ∈ U → ‖f i y‖ ≤ C)
    (ht : ∀ y ∈ U, Tendsto (fun i => f i y) l (𝓝 (g y))) :
    AnalyticOnNhd ℂ g U := by
  refine analytic_of_lines ho ⟨fun y hy => ?_,fun y hy v => ?_⟩
  · obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho _ hy
    apply ContinuousAt.continuousWithinAt
    rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
    have hlim : Tendsto (fun w => (C+C)/r * dist w y) (𝓝 y) (𝓝 0) := by
      simpa using ((continuous_id.tendsto y).dist (tendsto_const_nhds (x := y))).const_mul ((C+C)/r)
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
    filter_upwards [Metric.ball_mem_nhds _ hr] with z hz
    refine le_of_tendsto ((ht _ (hs hz)).dist (ht y hy)) (Eventually.of_forall fun i =>
      Complex.dist_le_div_mul_dist_of_mapsTo_ball ((hd i).mono hs) (fun w hw => ?_) hz)
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact (norm_sub_le ..).trans (add_le_add (hb i _ (hs hw)) (hb i _ hy))
  · let a (t : ℂ) := y+t • v
    have ha : Differentiable ℂ a := by unfold a; fun_prop
    have hO := ho.preimage ha.continuous
    have h₀ : (0:ℂ) ∈ a ⁻¹' U := by simpa [a]
    have hD (i) : DifferentiableOn ℂ (f i ∘ a) (a ⁻¹' U) :=
      (hd i).comp ha.differentiableOn (mapsTo_preimage ..)
    have h' := local_uniform (f := g ∘ a) hO hD (fun i _ hw => hb i _ hw) (fun _ hw => ht _ hw)
    exact (h'.differentiableOn (Eventually.of_forall hD) hO).differentiableAt (hO.mem_nhds h₀)

lemma local_limit {f : ι → E → F} {g : E → F} {C : ℝ}
    (hU : U ∈ 𝓝 x) (hd : ∀ᶠ i in l, DifferentiableOn ℂ (f i) U ∧ ∀ y ∈ U, ‖f i y‖ ≤ C)
    (ht : ∀ y ∈ U, Tendsto (fun i => f i y) l (𝓝 (g y))) : AnalyticAt ℂ g x := by
  classical
  let p (i) := DifferentiableOn ℂ (f i) U ∧ ∀ y ∈ U, ‖f i y‖ ≤ C
  obtain ⟨i,hi⟩ := hd.exists
  let a (j : ι) := if p j then j else i
  have ha (j : ι) : p (a j) := by unfold a; split <;> assumption
  refine bounded_limit (l := l) (f := fun j => f (a j)) (g := g) (C := C) isOpen_interior
    (fun j => (ha j).1.mono interior_subset)
    (fun j y hy => (ha j).2 y (interior_subset hy)) (fun y hy => ?_)
    x (mem_interior_iff_mem_nhds.mpr hU)
  exact (ht y (interior_subset hy)).congr' (hd.mono fun j hj => by
    simp only [show a j = j from if_pos hj])

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : Word → H} {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}

lemma evolve_analytic (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V) {a : E → TubePoint} {f : E → H} (ha : AnalyticAt ℂ a x)
    (hf : AnalyticAt ℂ f x) (hx : a x ∈ upper) :
    AnalyticAt ℂ (fun y => evolve V (a y) (f y)) x := by
  let D := {y | AnalyticAt ℂ a y ∧ AnalyticAt ℂ f y ∧ a y ∈ upper ∧ ‖f y‖ < ‖f x‖+1}
  have hd : D ∈ 𝓝 x := by
    filter_upwards [ha.eventually_analyticAt,hf.eventually_analyticAt,
      ha.continuousAt.eventually (upper_open.mem_nhds hx),
      hf.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))] with y h₁ h₂ h₃ h₄
    exact ⟨h₁,h₂,h₃,h₄⟩
  refine local_limit (f := fun n y => (approx V n (a y)).val (f y)) (C := ‖f x‖+1) hd
    (Eventually.of_forall fun n => ⟨fun y hy => ?_,fun y hy => ?_⟩)
    (fun y hy => evolve_limit hi hc hv (upper_sub hy.2.2.1) _)
  · have h₁ := ((bicomm (shifts V)).toSubalgebra.toSubmodule.subtypeL.differentiableAt
      (𝕜 := ℂ)).comp y ((approx_analytic V n _).comp hy.1).differentiableAt
    exact (h₁.clm_apply hy.2.1.differentiableAt).differentiableWithinAt
  · exact ((approx V n (a y)).val.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (approx_norm (shifts_abelian hi hv) n (upper_sub hy.2.2.1))).trans hy.2.2.2.le)

end
end ConformalQFT.Spacetime.Wick
