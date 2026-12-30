import ConformalQFT.WightmanLocalPair

/-! Local commutativity. Remove the first height at a fixed delay,
then the delay, then the compact test cutoffs. All three limits are
strong in the Hilbert space. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace
namespace ConformalQFT.Spacetime.Wick
open Projective
noncomputable section
set_option maxHeartbeats 1400000
variable {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : Word → H}
    {n m : ℕ} {s t : ℝ} {a : Points m} {f : Tests (n+2)}

def held (f : Tests n) : PatchTest (supports f) := ⟨tensor f,tensor_support f⟩

lemma supports_compact {f : Tests n} (hf : ∀ i, HasCompactSupport (f i)) :
    IsCompact (supports f) := by
  rw [show supports f = univ.pi (fun i => tsupport (f i)) by ext; simp [supports]]
  exact isCompact_univ_pi hf

lemma delayed_swap_integral (V : Word → H) (f : Tests (n+2)) (s t : ℝ)
    (hi : Integrable (fun x => tensor (f ∘ exchange n) x • packet V (stagger s t x))) :
    (∫ x, tensor (f ∘ exchange n) x • packet V (stagger s t x)) =
      ∫ x, tensor f x • packet V (stagger s t (x ∘ exchange n)) := by
  have hm := exchange_preserves n
  have h := integral_map hm.measurable.aemeasurable
    (f := fun x => tensor (f ∘ exchange n) x • packet V (stagger s t x))
    (by rw [hm.map_eq]; exact hi.aestronglyMeasurable)
  rw [hm.map_eq] at h
  simpa only [tensor_exchange] using h

variable (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V) (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν)
    (hd : Δ ≤ 1)
include hi hc hv he hd

lemma delayed_difference (a : Points m) (hs : 0 ≤ s) (ht : 0 < t)
    (hf : ∀ i, HasCompactSupport (f i)) :
    ⟪packet V a,patchValue (delayed V s) (held f) t⟫_ℂ -
      ⟪packet V a,patchValue (delayed V s) (held (f ∘ exchange n)) t⟫_ℂ =
      ∫ x, tensor f x * difference V a s t x := by
  have h₁ := delay_integrable hi hc hv he hd (supports_compact hf) (held f) hs ht
  have h₂ := delay_integrable hi hc hv he hd
    (supports_compact (f := f ∘ exchange n) (fun i => hf _)) (held (f ∘ exchange n)) hs ht
  dsimp only [held] at h₁ h₂
  have h₃ : Integrable (fun x => tensor f x • packet V (stagger s t (x ∘ exchange n))) := by
    have h := (exchange_preserves n).integrable_comp_of_integrable h₂
    exact h.congr (ae_of_all _ fun x => by simp only [Function.comp_apply,tensor_exchange])
  change ⟪packet V a,∫ x, tensor f x • packet V (stagger s t x)⟫_ℂ -
    ⟪packet V a,∫ x, tensor (f ∘ exchange n) x • packet V (stagger s t x)⟫_ℂ = _
  rw [delayed_swap_integral V f s t h₂,← inner_sub_right,← integral_sub h₁ h₃,
    ← integral_inner (h₁.sub' h₃)]
  simp only [inner_sub_right,inner_smul_right,difference,mul_sub]

lemma delayed_equal (ha : a ∈ buffer m 0) (hs : s ∈ Ioc (0:ℝ) 1)
    (hf : ∀ i, HasCompactSupport (f i)) (hsep : separated (f 0) (f 1)) :
    ⟪packet V a,patchLimit (delayed V s) (held f)⟫_ℂ =
      ⟪packet V a,patchLimit (delayed V s) (held (f ∘ exchange n))⟫_ℂ := by
  have h (g : Tests (n+2)) (hg : ∀ i, HasCompactSupport (g i)) :=
    (tendsto_const_nhds (x := packet V a)).inner (𝕜 := ℂ)
      (delay_inner_limit hi hc hv he hd (supports_compact hg) (held g) hs)
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique_of_eventuallyEq ((h f hf).sub (h _ (fun _ => hf _)))
    (difference_limit hi hc hv he hd ha hs.1 (patch_compact (supports_compact hf) (held f)) hsep) ?_
  exact Jet.near.mono fun _ ht => delayed_difference hi hc hv he hd a hs.1.le ht.1 hf

lemma compact_exchange (hf : ∀ i, HasCompactSupport (f i)) (hsep : separated (f 0) (f 1)) :
    products V (List.ofFn f) = products V (List.ofFn (f ∘ exchange n)) := by
  apply sub_eq_zero.mp
  refine point_total hi hc hv he hd ((cyclic V).sub_mem (products_mem V _) (products_mem V _)) ?_
  intro k y hy
  rw [inner_eq_zero_symm,inner_sub_right,sub_eq_zero,products_ofFn,products_ofFn]
  have h (g : Tests (n+2)) (hg : ∀ i, HasCompactSupport (g i)) :=
    (tendsto_const_nhds (x := point V y)).inner (𝕜 := ℂ)
      (delay_outer_limit hi hc hv he hd (supports_compact hg) (held g))
  exact tendsto_nhds_unique_of_eventuallyEq (h f hf) (h _ (fun _ => hf _))
    (Jet.near.mono fun _ hs => delayed_equal hi hc hv he hd (wick_buffer.mpr hy) hs hf hsep)

lemma full_exchange (hsep : separated (f 0) (f 1)) :
    field V (List.ofFn f) = field V (List.ofFn (f ∘ exchange n)) := by
  have h (g : Tests (n+2)) := fields_converge hi hc hv he hd
    (a := fun R => restrictTest R ∘ g) (restrict_limit g)
  refine tendsto_nhds_unique_of_eventuallyEq (h f) (h _) ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
  refine Subtype.ext (compact_exchange hi hc hv he hd (f := restrictTest R ∘ f)
    (fun i => restrictTest_compact hR _) ?_)
  exact fun x hx y hy => hsep x (restrictTest_support hR _ hx) y (restrictTest_support hR _ hy)

lemma locality {f g : Test} (h : separated f g) (u : List Test) :
    products V (f::g::u) = products V (g::f::u) := by
  induction u using List.ofFnRec with
  | h n a =>
    let F : Tests (n+2) := Fin.cons f (Fin.cons g a)
    have hh : separated (F 0) (F 1) := by
      change separated (F 0) (F (0:Fin (n+1)).succ)
      simpa only [F,Fin.cons_zero,Fin.cons_succ] using h
    have h₁ : List.ofFn F = f::g::List.ofFn a := by
      simp only [F,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ]
    have h₂ : List.ofFn (F ∘ exchange n) = g::f::List.ofFn a := ofFn_exchange _ _ _
    have h' := full_exchange hi hc hv he hd hh
    rw [h₁,h₂] at h'
    exact congrArg Subtype.val h'

theorem scalar_field : ScalarField (field V) := by
  refine ⟨?_,field_dense _,hermitian hi hc hv he hd (euclidean hi hc) (symmetric hc),
    field_tempered hi hc hv he hd,fun _ _ h u => Subtype.ext (locality hi hc hv he hd h u)⟩
  change ‖products V []‖ = 1
  rw [products_nil hi hc hv he hd,hv.vacuum]

end
end ConformalQFT.Spacetime.Wick
