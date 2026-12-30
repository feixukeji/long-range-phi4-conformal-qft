import ConformalQFT.WightmanCauchy

/-! From line holomorphy to norm-convergent multivariate power series.
An induction on the number of complex directions uses one Cauchy
integral at each step. The other circles are compact parameters. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1400000
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] {U : Set E} {f : E → H}

def AlongLines (f : E → H) (U : Set E) :=
  ContinuousOn f U ∧ ∀ x ∈ U, ∀ v : E, DifferentiableAt ℂ (fun t : ℂ => f (x+t • v)) 0

omit [CompleteSpace H] in
lemma AlongLines.at_param (h : AlongLines f U) {x v : E} {z : ℂ} (hz : x+z • v ∈ U) :
    DifferentiableAt ℂ (fun t : ℂ => f (x+t • v)) z := by
  have he : (fun t : ℂ => f (x+t • v)) =
      (fun w : ℂ => f (x + z • v + w • v)) ∘ (fun t => t-z) := by
    ext t
    simp only [Function.comp_apply,sub_smul,add_assoc,add_sub_cancel]
  rw [he]
  exact DifferentiableAt.comp z (by simpa only [sub_self] using h.2 _ hz v)
    (differentiableAt_id.sub_const _)

namespace Cauchy
variable {ι : Type} {K : Type} [TopologicalSpace K] [CompactSpace K]

private lemma room (ho : IsOpen U) (p : K → E) (hp : Continuous p) (hu : ∀ k, p k ∈ U) (v : E) :
    ∃ r > (0:ℝ), ∀ᶠ y in 𝓝 (0:E), ∀ k, ∀ z ∈ Metric.closedBall (0:ℂ) r,
      p k + z • v + y ∈ U := by
  have he : ∀ᶠ a : E × ℂ in 𝓝 (0,0), ∀ k ∈ (univ : Set K), p k + a.2 • v + a.1 ∈ U := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro k _
    have hc : Continuous (fun z : (E × ℂ) × K => p z.2 + z.1.2 • v + z.1.1) := by fun_prop
    exact (hc.tendsto ((0,0),k)).eventually (ho.mem_nhds (by simpa using hu k))
  rw [nhds_prod_eq] at he
  obtain ⟨A,hA,B,hB,h⟩ := mem_prod_iff.mp he
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp hB
  refine ⟨r/2,half_pos hr,?_⟩
  filter_upwards [hA] with y hy k z hz
  exact @h (y,z) ⟨hy,hR (Metric.closedBall_subset_ball (half_lt_self hr) hz)⟩ k trivial

lemma family_series (ho : IsOpen U) (hf : AlongLines f U)
    (a : ι → E →L[ℂ] ℂ) (b : ι → E) (s : Finset ι)
    (K : Type) [TopologicalSpace K] [CompactSpace K]
    (p : K → E) (hp : Continuous p) (hu : ∀ k, p k ∈ U) :
    ∃ F : E → C(K,H), AnalyticAt ℂ F 0 ∧
      ∀ᶠ y in 𝓝 (0:E), ∀ k, F y k = f (p k + ∑ i ∈ s, a i y • b i) := by
  classical
  induction s using Finset.induction_on generalizing K with
  | empty =>
    let g : C(K,H) := ⟨f ∘ p,hf.1.comp_continuous hp hu⟩
    exact ⟨fun _ => g,analyticAt_const,Eventually.of_forall fun _ _ => by simp [g]⟩
  | @insert i s hi ih =>
    obtain ⟨r,hr,hR⟩ := room ho p hp hu (b i)
    let p' (k : K × Rim r) := p k.1 + k.2.val • b i
    have hp' : Continuous p' := by unfold p'; fun_prop
    have hu' (k : K × Rim r) : p' k ∈ U := by
      simpa only [add_zero] using hR.self_of_nhds k.1 k.2.val
        (Metric.sphere_subset_closedBall k.2.property)
    obtain ⟨G,hG,he⟩ := ih _ p' hp' hu'
    let W (y : E) := resolvent K r (a i y)
    have ha : AnalyticAt ℂ W 0 :=
      (show AnalyticAt ℂ (resolvent K r) (a i 0) by rw [map_zero]; exact resolvent_analytic _ hr).comp
        ((a i).analyticAt _)
    have hsum : Tendsto (fun y => ∑ j ∈ s, a j y • b j) (𝓝 (0:E)) (𝓝 0) := by
      have h : Continuous (fun y => ∑ j ∈ s, a j y • b j) := by fun_prop
      simpa using h.tendsto 0
    let J := integrate (K := K) (H := H) hr
    refine ⟨fun y => J (W y • G y), (J.analyticAt _).comp (smul_analytic ha hG),?_⟩
    filter_upwards [he,hsum.eventually hR,((a i).continuous.norm.tendsto 0).eventually
      (gt_mem_nhds (show ‖a i 0‖ < r by simpa))] with y hy hU hy' k
    let d := ∑ j ∈ s, a j y • b j
    have hh (z : ℂ) (hz : z ∈ Metric.closedBall (0:ℂ) r) : p k + d + z • b i ∈ U := by
      rw [add_right_comm]
      exact hU k z hz
    rw [Finset.sum_insert hi,← add_assoc,add_right_comm]
    refine reproduce hr (g := fun z => f (p k + d + z • b i)) hy'
      (fun z hz => (hf.at_param (hh z hz)).differentiableWithinAt) (G y) k ?_
    intro u
    rw [hy]
    unfold p' d
    rw [add_right_comm]

end Cauchy

lemma analytic_of_lines [FiniteDimensional ℂ E] (ho : IsOpen U) (hf : AlongLines f U) :
    AnalyticOnNhd ℂ f U := by
  intro x hx
  let B := Module.finBasis ℂ E
  let a (i) := (B.coord i).toContinuousLinearMap
  obtain ⟨F,hF,he⟩ := Cauchy.family_series ho hf a B Finset.univ Unit (fun _ => x)
    continuous_const (fun _ => hx)
  let G := ContinuousMap.evalCLM ℂ (M := H) ()
  have h : AnalyticAt ℂ (fun y => F (y-x) ()) x :=
    (G.analyticAt _).comp (f := fun y => F (y-x))
      ((show AnalyticAt ℂ F (x-x) by rwa [sub_self]).comp
        (f := fun y => y-x) (analyticAt_id.sub analyticAt_const))
  refine h.congr ?_
  have ht : Tendsto (fun y => y-x) (𝓝 x) (𝓝 0) := by
    simpa using (continuous_id.tendsto x).sub_const x
  filter_upwards [ht.eventually he] with y hy
  rw [hy,show (∑ i, a i (y-x) • B i) = y-x from B.sum_repr _,add_sub_cancel]

end
end ConformalQFT.Spacetime.Wick
