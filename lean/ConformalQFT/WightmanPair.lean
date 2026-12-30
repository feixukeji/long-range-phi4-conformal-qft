import ConformalQFT.WightmanJoin

/-! Inner products of the holomorphic vectors are the reflected scalar
functions. The first argument is continued along the conjugate line. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace ComplexConjugate
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1350000
variable {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : Word → H}
    {n m : ℕ} {z : Points n} {w : Points m} {x : Sites n} {y : Sites m}
    (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V) (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν) (hd : Δ ≤ 1)
    (h1 : E1 S) (h3 : E3 S)
include hi hc hv he hd h1 h3

lemma pair_real (hx : x ∈ euclideanBuffer n 0) (hy : y ∈ euclideanBuffer m 0) :
    ⟪packet V (rotate x),packet V (rotate y)⟫_ℂ = scalar V (joined (rotate x) (rotate y)) := by
  have hz := joined_mem (wick_buffer.mpr hx) (wick_buffer.mpr hy)
  change joined (rotate x) (rotate y) ∈ tube _ at hz
  rw [joined_rotate] at hz
  rw [packet_inner hi hc he hv hx hy,joined_rotate]
  exact (gram_turn h3 hx hy).symm.trans (scalar_wick hi hc hv he hd h1 (ordered_tube.mp hz)).symm

lemma pair_left (hx : x ∈ euclideanBuffer n 0) (hw : w ∈ buffer m 0) :
    ⟪packet V (rotate x),packet V w⟫_ℂ = scalar V (joined (rotate x) w) := by
  have hz : rotate x ∈ buffer n 0 := wick_buffer.mpr hx
  have hF : AnalyticOnNhd ℂ (fun v : Points m => ⟪packet V (rotate x),packet V v⟫_ℂ)
      (buffer m 0) := fun _ h =>
    ((innerSL ℂ (packet V (rotate x))).analyticAt _).comp (packet_analytic hi hc he hv hd m _ h)
  have hG : AnalyticOnNhd ℂ (fun v : Points m => scalar V (joined (rotate x) v))
      (buffer m 0) := fun v h =>
    (scalar_analytic hi hc hv he hd _ _ (joined_mem hz h)).comp (joined_analytic_right _ v)
  exact buffer_identity hF hG (fun _ hy => pair_real hi hc hv he hd h1 h3 hx hy) hw

lemma packet_pair (hz : z ∈ buffer n 0) (hw : w ∈ buffer m 0) :
    ⟪packet V z,packet V w⟫_ℂ = scalar V (joined z w) := by
  have h : Continuous (lineTo z) := continuous_iff_continuousAt.mpr fun t =>
    (line_analytic z t).continuousAt
  obtain ⟨D,ho,hc',hs,h₀,h₁⟩ := line_domain ((buffer_open n 0).preimage h)
    (fun _ ht => line_buffer hz ht)
  let F (t : ℂ) := ⟪packet V w,packet V (lineTo z t)⟫_ℂ
  let G := scalar V ∘ dualLine z w
  have hF : AnalyticOnNhd ℂ F D := fun t ht => ((innerSL ℂ (packet V w)).analyticAt _).comp
    ((packet_analytic hi hc he hv hd n _ (hs ht)).comp (line_analytic z t))
  have hG : AnalyticOnNhd ℂ (conj ∘ G ∘ conj) D := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro t ht
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_conj_conj_iff.mpr
    have hm : dualLine z w (conj t) ∈ tube (n+m) := by
      rw [dualLine,starRingEnd_self_apply]
      exact joined_mem (hs ht) hw
    exact ((scalar_analytic hi hc hv he hd _ _ hm).comp (dualLine_analytic _ _ _)).differentiableAt
  have hEq : EqOn F (conj ∘ G ∘ conj) D := by
    refine identity_real hc' h₀ hF hG ?_
    have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    filter_upwards [ht.eventually (ho.mem_nhds h₀)] with t ht
    have hm : lineTo z t ∈ buffer n 0 := hs ht
    rw [line_real] at hm
    simp only [zero_add,F,G,Function.comp_apply,dualLine,starRingEnd_self_apply,line_real]
    rw [← pair_left hi hc hv he hd h1 h3 (wick_buffer.mp hm) hw,inner_conj_symm]
  have hh := congrArg (starRingEnd ℂ) (hEq h₁)
  simpa only [F,G,Function.comp_apply,dualLine,starRingEnd_self_apply,line_end,
    inner_conj_symm] using hh

end
end ConformalQFT.Spacetime.Wick
