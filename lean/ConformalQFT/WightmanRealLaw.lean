import ConformalQFT.WightmanReach

/-! The real test law on a bounded chart. Both sides are obtained
as limits of the same two-parameter integral. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
namespace ConformalQFT.Spacetime.Projective
open Wick
noncomputable section
set_option maxHeartbeats 1450000
attribute [local instance] cyclic_complete
variable {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : Word → H}
    {A : Motion} {n : ℕ} {K : Set (Sites n)} {f g : Tests n} {δ : ℝ} {U : Operator V}
    (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V) (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν)
    (hd : Δ ≤ 1)
include hi hc hv he hd

lemma state_integral (f : Kernel n) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x => f x • state V (plane (height t) x)) ∧
      (∫ x, f x • state V (plane (height t) x)) =
        (cyclic V).orthogonalProjectionOnto (rayIntegral (raised V) f t) := by
  let P := (cyclic V).orthogonalProjectionOnto
  have h := raised_integrable hi hc hv he hd f (w := height t) (by simpa)
  have heq : (fun x => f x • state V (plane (height t) x)) =
      P ∘ (fun x => f x • raised V (height t) x) := funext fun x => (map_smul P _ _).symm
  rw [heq]
  exact ⟨P.integrable_comp h,P.integral_comp_comm h⟩

lemma field_limit (f : Tests n) :
    Tendsto (fun t => ∫ x, tensor f x • state V (plane (height t) x)) (𝓝[>] 0)
      (𝓝 (field V (List.ofFn f))) := by
  let P := (cyclic V).orthogonalProjectionOnto
  have h := (P.continuous.tendsto _).comp (product_limit hi hc hv he hd f)
  have h' : P (products V (List.ofFn f)) = field V (List.ofFn f) :=
    (cyclic V).orthogonalProjectionOnto_mem_subspace_eq_self (field V (List.ofFn f))
  rw [h'] at h
  exact h.congr' (Jet.near.mono fun t ht => (state_integral hi hc hv he hd _ ht.1).2.symm)

lemma transport_input (hf : supports f ⊆ K)
    (hr : ∀ t ∈ Ioc (0:ℝ) 1, ∀ x ∈ K, U (state V (plane (height t) x)) =
      transformed V Δ A (plane (height t) x)) :
    Tendsto (pairAt (pulled V Δ A 0) (tensor f)) (𝓝[>] 0) (𝓝 (U (field V (List.ofFn f)))) := by
  let T := U.toContinuousLinearEquiv.toContinuousLinearMap
  refine ((T.continuous.tendsto _).comp (field_limit hi hc hv he hd f)).congr' ?_
  filter_upwards [Jet.near] with t ht
  rw [Function.comp_apply,← T.integral_comp_comm (state_integral hi hc hv he hd _ ht.1).1]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [map_smul,pulled_zero]
  by_cases hx : x ∈ K
  · exact congrArg (tensor f x • ·) (hr t ht x hx)
  have hx' : x ∉ tsupport (tensor f) := fun h => hx (hf (tensor_support f h))
  simp [image_eq_zero_of_notMem_tsupport hx']

lemma transport_output (hK : IsCompact K) (h : regular A K) (hf : supports f ⊆ K)
    (hg : ∀ i, transforms Δ A.val (f i) (g i)) :
    Tendsto (fun s => ∫ x, tensor f x • pulled V Δ A s (realSites x)) (𝓝[>] 0)
      (𝓝 (field V (List.ofFn g))) := by
  refine (field_limit hi hc hv he hd g).congr fun s => ?_
  rw [push_integral (fun y => state V (plane (height s) y)) hK hf
    (fun _ hx => h.positive hx) hg]
  simp only [pulled,twice_real]

lemma local_covariance (hK : IsCompact K) (h : regular A K) (hf : supports f ⊆ K)
    (hg : ∀ i, transforms Δ A.val (f i) (g i))
    (hr : ∀ t ∈ Ioc (0:ℝ) 1, ∀ x ∈ K, U (state V (plane (height t) x)) =
      transformed V Δ A (plane (height t) x)) :
    U (field V (List.ofFn f)) = field V (List.ofFn g) := by
  let k : PatchTest K := ⟨tensor f,(tensor_support f).trans hf⟩
  obtain ⟨C,hC⟩ := pulled_control hi hc hv he hd hK h
  have h₁ := patch_limit hK (hC 0 (left_mem_Icc.mpr zero_le_one)) k
  exact (tendsto_nhds_unique (transport_input hi hc hv he hd hf hr) h₁).trans
    (tendsto_nhds_unique (pull_limit hi hc hv he hd hK h k)
      (transport_output hi hc hv he hd hK h hf hg))

variable {L : Motion → Operator V} (hδ : δ ∈ Ioc (0:ℝ) 1) (hb : Metric.ball pole δ ⊆ upper)
    (hL : ∀ᶠ A in 𝓝 (1:Motion), ∀ n, ∀ z ∈ core n δ, L A (state V z) = transformed V Δ A z)
include hδ hb hL

lemma patch_covariance (hK : IsCompact K) :
    ∀ᶠ A in 𝓝 (1:Motion), ∀ f g : Tests n, supports f ⊆ K →
      (∀ i, transforms Δ A.val (f i) (g i)) →
      L A (field V (List.ofFn f)) = field V (List.ofFn g) := by
  obtain ⟨z,hz⟩ := (overlap_near hδ.1).self_of_nhds n
  filter_upwards [hL,height_uniform K hK,bridge_near hK (core_subset hb hz.1)]
    with A hA hr hbr f g hf hg
  refine local_covariance hi hc hv he hd hK hr hf hg fun t ht x hx => ?_
  exact propagate hi hc hv he hd hz.1 (hA n) (reachable hr hx (hbr x hx) ht)

lemma list_covariance (R : ℝ) (n : ℕ) :
    ∀ᶠ A in 𝓝 (1:Motion), ∀ f : List Test, f.length = n →
      (∀ u ∈ f, tsupport u ⊆ Metric.closedBall (0:R3) R) →
      ∀ g, List.Forall₂ (transforms Δ A.val) f g → L A (field V f) = field V g := by
  let K (n : ℕ) := (univ : Set (Fin n)).pi (fun _ => Metric.closedBall (0:R3) R)
  have hK : IsCompact (K n) := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  filter_upwards [patch_covariance hi hc hv he hd hδ hb hL hK] with A hA u hu hs v h
  subst n
  obtain ⟨f,g,hf,hg,hfg⟩ := tuples_of_relation h
  rw [hf,hg]
  exact hA f g (fun x hx i _ => hs _ (hf.symm ▸ List.mem_ofFn.mpr ⟨i,rfl⟩) (hx i)) hfg

end
end ConformalQFT.Spacetime.Projective
