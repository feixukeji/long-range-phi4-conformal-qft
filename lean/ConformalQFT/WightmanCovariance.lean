import ConformalQFT.WightmanPoincare

/-! The strongly continuous covering-group representation on the
cyclic space satisfies the global Poincaré and local conformal field
laws, with positive denominators on the whole prescribed ball. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
namespace ConformalQFT.Spacetime.Projective
open Wick
noncomputable section
set_option maxHeartbeats 1250000
attribute [local instance] cyclic_complete
variable {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : Word → H}
    {δ : ℝ} (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V) (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν)
    (hd : Δ ≤ 1) (hg : GloballyConformal Δ S)
include hi hc hv he hd

lemma covariant {L : Motion → Operator V} (hδ : δ ∈ Ioc (0:ℝ) 1) (hb : Metric.ball pole δ ⊆ upper)
    (hL : ∀ᶠ A in 𝓝 (1:Motion), ∀ n, ∀ z ∈ core n δ, L A (state V z) = transformed V Δ A z)
    (hl : Transport.LocalLaw L) : Covariant Δ (Transport.integrate hl) (field V) := by
  constructor
  · intro p hp f g h
    obtain ⟨a,b,hf,hg',hab⟩ := tuples_of_relation h
    rw [hf,hg']
    exact full_poincare hi hc hv he hd hδ hb hL hl hp hab
  intro R _ n
  let e := pathOf (fun _ => 1) continuous_const rfl
  have hp : Tendsto (fun p => pos p 1) (𝓝 e) (𝓝 1) := (continuous_pos_time 1).tendsto e
  let K := Metric.closedBall (0:R3) R
  have hK : IsCompact K := isCompact_closedBall _ _
  have h := (Transport.local_eq hl).and ((hp.eventually (positive_near K hK)).and
    (hp.eventually (list_covariance hi hc hv he hd hδ hb hL R n)))
  obtain ⟨N,hN,hopen,he'⟩ := mem_nhds_iff.mp h
  refine ⟨N,hopen,fun p hp => ?_,fun p hp => ?_⟩
  · have hp' : p = e := Subtype.ext (ContinuousMap.ext hp)
    rwa [hp']
  obtain ⟨ht,hpos,hlaw⟩ := hN hp
  refine ⟨hpos,fun f hf hs => ⟨?_,?_⟩⟩
  · exact transforms_list Δ (pos p 1) f (fun u hu =>
      hK.of_isClosed_subset (isClosed_tsupport _) (hs u hu)) (fun u hu x hx => hpos _ (hs u hu hx))
  intro g hg'
  rw [ht]
  exact hlaw f hf hs g hg'

include hg in
theorem covering_action :
    ∃ U : Lift → Operator V, UnitaryAction U (field V []) ∧ Covariant Δ U (field V) := by
  obtain ⟨δ,L,hl,hδ,hb,hu,hL⟩ := representation hi hc hv he hd hg
  exact ⟨_,hu,covariant hi hc hv he hd hδ hb hL hl⟩

end
end ConformalQFT.Spacetime.Projective
