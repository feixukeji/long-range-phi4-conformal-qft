import ConformalQFT.WightmanLocalAction

/-! Strong continuity and integration to the based-path cover. The
point action is retained on an open patch common to the local group. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace
namespace ConformalQFT.Spacetime.Projective
open Wick
noncomputable section
set_option maxHeartbeats 1250000
attribute [local instance] cyclic_complete
variable {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : Word → H}
    {n : ℕ} {z : Points n} {δ : ℝ}

omit [CompleteSpace H] in
lemma isometry_norm_le (U : H ≃ₗᵢ[ℂ] H) :
    ‖U.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  change ‖U v‖ ≤ _
  rw [U.norm_map,one_mul]

variable (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V) (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν)
    (hd : Δ ≤ 1) (hg : GloballyConformal Δ S)
include hi hc hv he hd

lemma transformed_cont (hz : z ∈ buffer n 0) :
    ContinuousAt (fun A => transformed V Δ A z) 1 := by
  have h := joint_motion (continuousAt_id (x := (1:Motion)))
  have hp : valid (extend 1) z := fun i => by simp
  have h₁ := h.tuple (continuousAt_const (y := z)) hp
  have hs := (state_analytic hi hc hv he hd n (mapped (extend 1) z) (by simpa)).continuousAt
  exact (h.weight continuousAt_const hp Δ).smul (hs.comp
    (f := fun A => mapped (extend A) z) h₁)

include hg
lemma local_strong (hδ : δ ∈ Ioc (0:ℝ) 1) (hb : Metric.ball pole δ ⊆ upper)
    (hu : ∀ᶠ A in 𝓝 (1:Motion), uniform δ A) (v : cyclic V) :
    ContinuousAt (fun A => localOp V Δ δ A v) 1 := by
  let L := localOp V Δ δ
  let T (A : Motion) := (L A).toContinuousLinearEquiv.toContinuousLinearMap
  have h₀ : ∀ n, (core n δ).Nonempty := fun n =>
    ((overlap_near hδ.1).self_of_nhds n).mono (fun _ h => h.1)
  have hs := source_dense hi hc hv he hd hb h₀
  have hl := local_action hi hc hv he hd hg hδ hb hu
  refine strong_at (l := 𝓝 (1:Motion)) (T := T) (S := T 1) hs (isometry_norm_le _)
    (Eventually.of_forall fun _ => isometry_norm_le _) ?_ v
  rintro ⟨n,z,hz⟩
  change Tendsto (fun A => localOp V Δ δ A (state V z)) _ (𝓝 (localOp V Δ δ 1 (state V z)))
  rw [hl.self_of_nhds n z hz]
  exact (transformed_cont hi hc hv he hd (core_subset hb hz)).tendsto.congr'
    (hl.mono fun _ h => (h n z hz).symm)

theorem representation :
    ∃ (δ : ℝ) (L : Motion → Operator V) (h : Transport.LocalLaw L),
      δ ∈ Ioc (0:ℝ) 1 ∧ Metric.ball pole δ ⊆ upper ∧
      UnitaryAction (Transport.integrate h) (field V []) ∧
      ∀ᶠ A in 𝓝 (1:Motion), ∀ n, ∀ z ∈ core n δ,
        L A (state V z) = transformed V Δ A z := by
  obtain ⟨δ,hδ,hb,hu⟩ := uniform_near
  have hl := local_law hi hc hv he hd hg hδ hb hu
  exact ⟨δ,localOp V Δ δ,hl,hδ,hb,
    Transport.unitary hl (local_strong hi hc hv he hd hg hδ hb hu)
      (local_vacuum hi hc hv he hd hg hδ hb hu),
    local_action hi hc hv he hd hg hδ hb hu⟩

end
end ConformalQFT.Spacetime.Projective
