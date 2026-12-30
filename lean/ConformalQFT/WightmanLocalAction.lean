import ConformalQFT.WightmanOpenSpan
import ConformalQFT.WightmanCover

/-! Local unitary operators from scalar covariance. The two families
have equal Gram matrices, and each is total by open-set uniqueness.
The overlap argument also gives the local multiplication law. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace ComplexConjugate
namespace ConformalQFT.Spacetime.Projective
open Wick
noncomputable section
set_option maxHeartbeats 1300000
attribute [local instance] cyclic_complete
variable {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : Word → H}
    {n m : ℕ} {z : Points n} {w : Points m} {δ : ℝ} {A B : Motion}

abbrev Operator (V : Word → H) := cyclic V ≃ₗᵢ[ℂ] cyclic V

def localOp (V : Word → H) (Δ δ : ℝ) (A : Motion) : Operator V := by
  classical
  exact if h : ∃ U : Operator V, ∀ n, ∀ z ∈ core n δ, U (state V z) = transformed V Δ A z
    then h.choose else 1

lemma transformed_product (hb : valid (extend B) z)
    (ha : valid (extend A) (mapped (extend B) z))
    (U : Operator V) (h : U (state V (mapped (extend B) z)) =
      transformed V Δ A (mapped (extend B) z)) :
    U (transformed V Δ B z) = transformed V Δ (A*B) z := by
  rw [transformed,map_smul,h,transformed,transformed,mapped_mul A hb,multiplier_mul Δ hb ha,
    smul_smul,mul_comm]

variable (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V) (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν)
    (hd : Δ ≤ 1) (hg : GloballyConformal Δ S)
include hi hc hv he hd

lemma state_pair (hz : z ∈ buffer n 0) (hw : w ∈ buffer m 0) :
    ⟪state V z,state V w⟫_ℂ = scalar V (joined z w) := by
  change ⟪(state V z : H),(state V w : H)⟫_ℂ = _
  rw [state_val hi hc hv he hd hz,state_val hi hc hv he hd hw]
  exact packet_pair hi hc hv he hd (euclidean hi hc) (symmetric hc) hz hw

variable (hδ : δ ∈ Ioc (0:ℝ) 1) (hb : Metric.ball pole δ ⊆ upper)
include hg hδ hb

lemma transformed_pair (hu : uniform δ A) (hz : z ∈ core n δ) (hw : w ∈ core m δ) :
    ⟪state V z,state V w⟫_ℂ = ⟪transformed V Δ A z,transformed V Δ A w⟫_ℂ := by
  have hz' := core_subset hb hz
  have hw' := core_subset hb hw
  obtain ⟨hp,hZ⟩ := hu.image hδ hb hz
  have hW := (hu.image hδ hb hw).2
  have hs := hu.safe_line hδ.1 (joined_mem hz' hw') (core_joined hz hw)
    (fun i => mem_closedBall_zero_iff.mpr (joined_bound hδ.2 hz hw i))
  rw [state_pair hi hc hv he hd hz' hw',transformed,transformed,inner_smul_left,inner_smul_right,
    state_pair hi hc hv he hd hZ hW,scalar_change hi hc hv he hd hg hu.1 hs (joined_nonzero hz' hw'),
    multiplier_joined Δ hp,mapped_joined,mul_assoc]

variable (hu : ∀ᶠ A in 𝓝 (1:Motion), uniform δ A)
include hu

lemma local_action :
    ∀ᶠ A in 𝓝 (1:Motion), ∀ n, ∀ z ∈ core n δ,
      localOp V Δ δ A (state V z) = transformed V Δ A z := by
  have hs := overlap_near hδ.1
  have h₀ : ∀ n, (core n δ).Nonempty := fun n =>
    (hs.self_of_nhds n).mono (fun _ h => h.1)
  have ht : Tendsto (fun A : Motion => A⁻¹) (𝓝 1) (𝓝 1) := by
    simpa using (continuous_inv.tendsto (1:Motion))
  filter_upwards [hu,ht.eventually hs] with A hA hA'
  obtain ⟨U,hU⟩ := extend_unitary (source (δ := δ) V) (target V Δ A)
    (source_dense hi hc hv he hd hb h₀) (target_dense hi hc hv he hd hδ hb hA hA')
    (fun i j => transformed_pair hi hc hv he hd hg hδ hb hA i.2.property j.2.property)
  have hex : ∃ U : Operator V, ∀ n, ∀ z ∈ core n δ, U (state V z) = transformed V Δ A z :=
    ⟨U,fun n z hz => hU ⟨n,z,hz⟩⟩
  rw [localOp,dif_pos hex]
  exact hex.choose_spec

lemma local_law : Transport.LocalLaw (localOp V Δ δ) := by
  have hL := local_action hi hc hv he hd hg hδ hb hu
  have h₁ : Tendsto (fun p : Motion × Motion => p.1*p.2) (𝓝 (1,1)) (𝓝 1) := by
    simpa using! (continuous_fst.mul continuous_snd).tendsto ((1,1) : Motion × Motion)
  filter_upwards [h₁.eventually hL,continuousAt_fst.eventually hL,
    continuousAt_snd.eventually hL,continuousAt_fst.eventually hu,
    continuousAt_snd.eventually (overlap_near hδ.1)] with p h₁ h₂ h₃ h₄ h₅
  refine state_ext hi hc hv he hd fun n => ?_
  obtain ⟨z,hz⟩ := h₅ n
  refine ⟨z,core_subset hb hz.1,?_⟩
  filter_upwards [(overlap_open _ _ _).mem_nhds hz] with w hw
  change _ = localOp V Δ δ p.1 (localOp V Δ δ p.2 _)
  rw [h₁ _ _ hw.1,h₃ _ _ hw.1]
  exact (transformed_product hw.2.1 (h₄.image hδ hb hw.2.2).1 _ (h₂ _ _ hw.2.2)).symm

lemma local_vacuum : ∀ᶠ A in 𝓝 (1:Motion), localOp V Δ δ A (field V []) = field V [] := by
  filter_upwards [local_action hi hc hv he hd hg hδ hb hu] with A hA
  have h₀ : (0:Points 0) ∈ core 0 δ := ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  have h := hA _ _ h₀
  rwa [state_empty hi hc hv he hd,transformed,state_empty hi hc hv he hd,
    multiplier,Fin.prod_univ_zero,one_smul] at h

end
end ConformalQFT.Spacetime.Projective
