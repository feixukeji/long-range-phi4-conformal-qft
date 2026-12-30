import ConformalQFT.WightmanCompactTests

/-! Transport along an arbitrary Poincaré path. Along the path compact
supports stay compact, so the local action determines the orbit. The
affine pullback then passes this identity to all Schwartz tests. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
namespace ConformalQFT.Spacetime.Projective
open Wick
noncomputable section
set_option maxHeartbeats 1400000
attribute [local instance] cyclic_complete
variable {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : Word → H}
    {A B : Motion} {n : ℕ} {f g : Tests n} {δ : ℝ} {p : Lift}

lemma compact_image {u v : Test} (h : Flat A)
    (hu : HasCompactSupport u) (hv : transforms Δ A.val u v) : HasCompactSupport v :=
  (IsCompact.image_of_continuousOn hu (f := chart A.val)
    (fun x _ => (smooth_chart (h.ne x)).continuousAt.continuousWithinAt)).of_isClosed_subset
      (isClosed_tsupport _) hv.2.1

lemma increment {u v w : Test} (hA : Flat A) (hB : Flat B)
    (hv : transforms Δ A.val u v) (hw : transforms Δ B.val u w) :
    transforms Δ (B/A).val v w := by
  rw [div_eq_mul_inv,(hB.mul hA.inv).transforms_iff]
  intro x
  obtain ⟨y,rfl⟩ := hA.onto x
  rw [chart_comp B (hA.inv.ne _),chart_reverse (hA.ne _),hB.transforms_iff.mp hw,
    hA.transforms_iff.mp hv]

lemma Flat.tensor_relation (h : Flat A) (hg : ∀ i, transforms Δ A.val (f i) (g i))
    (x : Sites n) : tensor g x = tensor f (push A⁻¹ x) := by
  rw [tensor_apply,tensor_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  have he := h.transforms_iff.mp (hg i) (chart (A⁻¹).val (x i))
  rw [show chart A.val (chart (A⁻¹).val (x i)) = x i by
    simpa only [inv_inv] using chart_reverse (h.inv.ne (x i))] at he
  exact congrArg Complex.ofReal he

variable (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V) (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν)
    (hd : Δ ≤ 1)
include hi hc hv he hd

lemma fields_converge {ι : Type} {l : Filter ι} {a : ι → Tests n}
    (ht : Tendsto (fun i => tensor (a i)) l (𝓝 (tensor f))) :
    Tendsto (fun i => field V (List.ofFn (a i))) l (𝓝 (field V (List.ofFn f))) := by
  obtain ⟨W,hW⟩ := field_tempered hi hc hv he hd n
  have hh (g : Tests n) : W (tensor g) = field V (List.ofFn g) := by
    obtain ⟨k,hk,h⟩ := hW g
    rw [show tensor g = k from DFunLike.ext _ _ (fun x => (tensor_apply g x).trans (hk x).symm),h]
  simpa only [Function.comp_def,hh] using (W.continuous.tendsto _).comp ht

variable {L : Motion → Operator V} (hδ : δ ∈ Ioc (0:ℝ) 1) (hb : Metric.ball pole δ ⊆ upper)
    (hL : ∀ᶠ A in 𝓝 (1:Motion), ∀ n, ∀ z ∈ core n δ, L A (state V z) = transformed V Δ A z)
    (hl : Transport.LocalLaw L)
include hδ hb hL hl

lemma compact_poincare (hp : poincare p) (hf : ∀ i, HasCompactSupport (f i))
    (hg : ∀ i, transforms Δ (endpoint p) (f i) (g i)) :
    Transport.integrate hl p (field V (List.ofFn f)) = field V (List.ofFn g) := by
  have h (t) : Flat (pos p t) := hp t
  choose F hF using fun t i => transforms_exists Δ (hf i)
    (A := pos p t) (fun x _ => by rw [h t]; norm_num)
  have h₀ : F 0 = f := by
    funext i
    have hh := (h 0).transforms_iff.mp (hF 0 i)
    simp only [pos_zero,Motion.one_val,chart_one] at hh
    exact DFunLike.ext _ _ fun x => hh x
  have h₁ : F 1 = g := funext fun i => (hF 1 i).unique (hg i)
  rw [← h₀,← h₁]
  refine Transport.orbit hl p (fun t => field V (List.ofFn (F t))) fun t => ?_
  have hk : IsCompact (supports (F t)) := by
    have heq : supports (F t) = univ.pi (fun i => tsupport (F t i)) := by
      ext; simp [supports]
    rw [heq]
    exact isCompact_univ_pi fun i => compact_image (h t) (hf i) (hF t i)
  have h' := patch_covariance hi hc hv he hd hδ hb hL hk
  filter_upwards [(Transport.nearby (continuous_pos_path p) t).eventually h'] with s hs
  exact (hs _ _ Subset.rfl (fun i => increment (h t) (h s) (hF t i) (hF s i))).symm

lemma full_poincare (hp : poincare p) (hg : ∀ i, transforms Δ (endpoint p) (f i) (g i)) :
    Transport.integrate hl p (field V (List.ofFn f)) = field V (List.ofFn g) := by
  let A := pos p 1
  have hA : Flat A := hp 1
  obtain ⟨T,hT⟩ := hA.inv.comp_kernel n
  let u (R : ℝ) : Tests n := restrictTest R ∘ f
  have hu (R : ℝ) (i : Fin n) : HasCompactSupport (u R i) := by
    by_cases h : 1 ≤ R
    · exact restrictTest_compact h _
    simp [u,restrictTest,h]
    exact HasCompactSupport.zero
  choose v hv' using fun R i => transforms_exists Δ (hu R i) (A := A)
    (fun x _ => by rw [hA]; norm_num)
  have ht : Tendsto (fun R => tensor (v R)) atTop (𝓝 (tensor g)) := by
    have heq : T (tensor f) = tensor g := DFunLike.ext _ _ fun x =>
      (hT _ _).trans (hA.tensor_relation hg x).symm
    rw [← heq]
    refine ((T.continuous.tendsto _).comp (restrict_limit f)).congr fun R => ?_
    exact DFunLike.ext _ _ fun x => (hT _ _).trans (hA.tensor_relation (hv' R) x).symm
  have hs := fields_converge hi hc hv he hd (a := u) (restrict_limit f)
  refine tendsto_nhds_unique (((Transport.integrate hl p).continuous.tendsto _).comp hs)
    ((fields_converge hi hc hv he hd ht).congr fun R => ?_)
  exact (compact_poincare hi hc hv he hd hδ hb hL hl hp (hu R) (hv' R)).symm

end
end ConformalQFT.Spacetime.Projective
