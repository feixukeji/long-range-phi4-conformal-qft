import ConformalQFT.WightmanVacuum
import ConformalQFT.WightmanTests

/-! Identification of every lifted translation from its field action,
and restriction of the joint spectral measure to the cyclic space. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1250000
variable {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : Word → H}
    {n : ℕ} {a : R3} {p : Lift}

lemma plane_add (a : R3) (x : Sites n) (w : ℂ) :
    plane w (x+fun _ => a) = offset (realPt a) (plane w x) := by
  funext i
  simp [plane,offset,realPt_add,add_comm,add_assoc]

lemma translate_relation (hp : isTranslation p a) (Δ : ℝ) (u : List Test) :
    List.Forall₂ (transforms Δ (endpoint p)) u (u.map (placeTest a)) := by
  rw [List.forall₂_map_right_iff,List.forall₂_same]
  intro f _
  have he : ⇑(placeTest a f) = fun x => f (x-a) := funext (place_apply a f)
  refine ⟨fun x _ => by rw [show denominator (endpoint p) x = 1 from hp.1 1 x]; norm_num,
    fun y hy => ?_,fun x _ => ?_⟩
  · have h : ⇑(placeTest a f) = f ∘ Homeomorph.subRight a := he
    rw [h,tsupport_comp_eq_preimage] at hy
    exact ⟨y-a,hy,by rw [hp.2,sub_add_cancel]⟩
  rw [hp.2,place_apply,add_sub_cancel_right,show denominator (endpoint p) x = 1 from hp.1 1 x,
    Real.one_rpow,one_mul]

variable (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V) (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν)
    (hd : Δ ≤ 1)
include hi hc hv he hd

lemma translate_products (a : R3) (u : List Test) :
    products V (u.map (placeTest a)) = evolve V (realPt a) (products V u) := by
  induction u using List.ofFnRec with
  | h n f =>
    rw [List.map_ofFn]
    have h := ((evolve V (realPt a)).continuous.tendsto _).comp (product_limit hi hc hv he hd f)
    refine tendsto_nhds_unique_of_eventuallyEq (product_limit hi hc hv he hd _) h ?_
    filter_upwards [Jet.near] with r hr
    let b : Sites n := fun _ => a
    change rayIntegral (raised V) (tensor (placeAll b f)) r =
      evolve V (realPt a) (rayIntegral (raised V) (tensor f) r)
    have ht := raised_integrable hi hc hv he hd (tensor f) (w := height r) (by simpa using hr.1)
    rw [rayIntegral,rayIntegral,← integral_add_right_eq_self _ b,
      ← ContinuousLinearMap.integral_comp_comm _ ht]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [tensor_place,add_sub_cancel_right,map_smul,raised,raised,plane_add,
      packet_shift hi hc hv he hd (realPt_closed a) (plane_mem _ (by simpa using hr.1))]

lemma identify_translation {U : Lift → cyclic V ≃ₗᵢ[ℂ] cyclic V}
    (hu : Covariant Δ U (field V)) (hp : isTranslation p a) (v : cyclic V) :
    (U p v : H) = evolve V (realPt a) v := by
  let A := (cyclic V).subtypeL.comp (U p).toContinuousLinearEquiv.toContinuousLinearMap
  let B := (evolve V (realPt a)).comp (cyclic V).subtypeL
  have h : A = B := by
    refine ContinuousLinearMap.ext fun w => ?_
    refine Set.EqOn.closure (s := (Submodule.span ℂ (range (field V)) : Set (cyclic V)))
      (f := A) (g := B) ?_ A.continuous B.continuous (field_dense V w)
    intro x hx
    induction hx using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨u,rfl⟩ := h
      change (U p (field V u) : H) = evolve V (realPt a) (products V u)
      rw [hu.1 p hp.1 u _ (translate_relation hp Δ u)]
      exact translate_products hi hc hv he hd _ _
    | zero => rw [map_zero,map_zero]
    | add _ _ _ _ h₁ h₂ => rw [map_add,map_add,h₁,h₂]
    | smul _ _ _ h₁ => rw [map_smul,map_smul,h₁]
  exact DFunLike.congr_fun h v

omit hd in
theorem translation_spectrum (hd' : Δ ∈ Ioo (1/50:ℝ) 1) (hn : NearestNeighborBound Δ S)
    (hg : Radial.Spectrum Δ S) {U : Lift → cyclic V ≃ₗᵢ[ℂ] cyclic V}
    (hu : Covariant Δ U (field V)) :
    TranslationSpectrum U (field V []) := by
  refine ⟨translations_exist,fun v h => ?_,fun v => ?_⟩
  · have hh (a : R3) : evolve V (realPt a) v = v := by
      rw [← identify_translation hi hc hv he hd'.2.le hu (translationPath_spec a),
        h _ _ (translationPath_spec a)]
    refine ⟨⟪V emptyWord,(v:H)⟫_ℂ,Subtype.ext ?_⟩
    change (v:H) = _ • products V []
    rw [products_nil hi hc hv he hd'.2.le]
    exact vacuum_unique hi hc hv he hd' hn hg v.property hh
  obtain ⟨ρ,hρ,hs,hr⟩ := evolve_measure hi hc hv v.val
  refine ⟨ρ,hρ,hs,fun a p hp => ?_⟩
  change ⟪(v:H),(U p v : H)⟫_ℂ = _
  rw [identify_translation hi hc hv he hd'.2.le hu hp,hr _ (realPt_closed _)]
  simp only [phase,pairing,realPt,Complex.ofReal_sub,Complex.ofReal_mul]

end
end ConformalQFT.Spacetime.Wick
