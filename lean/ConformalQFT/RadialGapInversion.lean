import ConformalQFT.RadialGapAction

/-! Inversion of a separated product test and the smeared radial inner
product. The Jacobian changes the test exponent from Δ−3 to −Δ. -/
namespace ConformalQFT.Radial
open MeasureTheory Filter Topology Set ConformalPhi4
open scoped InnerProductSpace ComplexConjugate
open Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {n m : ℕ} {u : Fin n → Test} {v : Fin m → Test}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Δ : ℝ} {ν : Law} {S : Moments} {V : Tuple → H} {D : ℝ → H →L[ℂ] H}
    {R : (R3 ≃ₗᵢ[ℝ] R3) → H ≃ₗᵢ[ℂ] H} {F : H ≃ₗᵢ[ℂ] H}

def exteriorTests (Δ : ℝ) (hu : Nice u) : Fin n → Test :=
  (isProdTest_pull (Δ-3) hu.product hu.2.1).1.schwartz

lemma exterior_compact (Δ : ℝ) (hu : Nice u) : Compact (exteriorTests Δ hu) :=
  (isProdTest_pull (Δ-3) hu.product hu.2.1).1.compact

def jacobianWeight (Δ : ℝ) (x : Fin n → R3) := ∏ i, ‖x i‖^(-2*Δ)

lemma jacobian_factor (Δ : ℝ) {x : R3} (hx : x ≠ 0) :
    ((‖x‖ ^ 2)⁻¹) ^ Module.finrank ℝ R3 * (‖J x‖ ^ 2) ^ (Δ-3) = ‖x‖^(-2*Δ) := by
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have ht : 0 < ‖x‖^2 := by positivity
  rw [norm_J,inv_pow ‖x‖,← Real.rpow_natCast,← Real.rpow_add (inv_pos.mpr ht),
    Real.inv_rpow ht.le,← Real.rpow_neg ht.le,← Real.rpow_natCast,← Real.rpow_mul hp.le]
  congr 1
  simp

theorem invert_weight (Δ : ℝ) (hu : Nice u) (G : (Fin n → R3) → ℝ) :
    (∫ x, weight (exteriorTests Δ hu) x * G x) =
      ∫ y, weight u y * (jacobianWeight Δ y * G (J ∘ y)) := by
  let A : Set (Fin n → R3) := {y | ∀ i, y i ≠ 0}
  have hA : IsOpen A := by
    rw [show A = ⋂ i, {x | x i ≠ 0} by ext; simp [A]]
    exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (continuous_apply i) continuous_const
  let T := fun y : Fin n → R3 => J ∘ y
  have him : T '' A = A := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩ i
      exact J_ne_zero (hy i)
    · exact fun hx => ⟨T x,fun i => J_ne_zero (hx i),funext fun i => J_J _⟩
  let dT := fun y : Fin n → R3 => ContinuousLinearMap.pi fun i =>
    (dJ (y i)).comp (ContinuousLinearMap.proj (φ := fun _ : Fin n => R3) i)
  have hd (y) (hy : y ∈ A) : HasFDerivWithinAt T (dT y) A y :=
    (hasFDerivAt_pi.mpr fun i => (hasFDerivAt_J (hy i)).comp y
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => R3) i).hasFDerivAt).hasFDerivWithinAt
  have hi : InjOn T A := fun _ _ _ _ h => funext fun i => J_injective (congrFun h i)
  have hz {f : Fin n → Test} (h : ∀ i, (0:R3) ∉ tsupport (f i)) {x} (hx : x ∉ A) :
      weight f x = 0 := by
    by_contra hne
    exact hx fun i e => h i (e ▸ weight_support hne i (mem_univ _))
  have he : ∀ x ∉ A, weight (exteriorTests Δ hu) x * G x = 0 :=
    fun _ hx => mul_eq_zero_of_left (hz (isProdTest_pull (Δ-3) hu.product hu.2.1).2 hx) _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero he,← him,
    integral_image_eq_integral_abs_det_fderiv_smul volume hA.measurableSet hd hi,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := A)
      (f := fun y => weight u y * (jacobianWeight Δ y * G (J ∘ y)))
      (fun _ hx => mul_eq_zero_of_left (hz hu.2.1 hx) _)]
  refine setIntegral_congr_fun hA.measurableSet fun y hy => ?_
  have he' (i) : exteriorTests Δ hu i (T y i) = (‖J (y i)‖^2)^(Δ-3) * u i (y i) := by
    simp only [exteriorTests,IsProdTest.schwartz_apply,ConformalPhi4.pull,T,Function.comp_apply,J_J]
  have hh : |(dT y).det| * (∏ i, (‖J (y i)‖^2)^(Δ-3)) = jacobianWeight Δ y := by
    rw [show (dT y).det = ∏ i, (dJ (y i)).det from ContinuousLinearMap.det_pi _,
      Finset.abs_prod,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [abs_det_dJ,jacobian_factor Δ (hy i)]
  simp only [weight,he',Finset.prod_mul_distrib,smul_eq_mul,← hh]
  unfold T
  ring

lemma append_preserves (n m : ℕ) :
    MeasurePreserving (fun z : (Fin n → R3) × (Fin m → R3) => Fin.append z.1 z.2)
      volume volume := by
  let e : Fin n ⊕ Fin m ≃ Fin (n+m) := finSumFinEquiv
  let u := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m => R3)).symm
  let v := MeasurableEquiv.piCongrLeft (fun _ => R3) e
  have hu : MeasurePreserving u volume volume := volume_measurePreserving_sumPiEquivProdPi_symm _
  have hv : MeasurePreserving v volume volume := volume_measurePreserving_piCongrLeft _ e
  have he : (fun z : (Fin n → R3) × (Fin m → R3) => Fin.append z.1 z.2) = v ∘ u := by
    funext z l
    obtain ⟨i,rfl⟩ := e.surjective l
    rw [Function.comp_apply,show v = MeasurableEquiv.piCongrLeft (fun _ => R3) e from rfl,
      MeasurableEquiv.piCongrLeft_apply_apply]
    cases i with
    | inl i => exact Fin.append_left _ _ _
    | inr i => exact Fin.append_right _ _ _
  rw [he]
  exact hv.comp hu

lemma paired_integral (hs : HasPointwiseCorrelations ν S) (u : Fin n → Test) (v : Fin m → Test) :
    (∫ φ, poly v φ * poly u φ ∂ν) =
      ∫ x, weight u x * ∫ y, weight v y * S (n+m) (Fin.append x y) := by
  have he (φ) : poly v φ * poly u φ = poly (Fin.append u v) φ := by rw [poly_append,mul_comm]
  simp_rw [he]
  unfold poly
  rw [hs.moment]
  let G := fun z => weight (Fin.append u v) z * S (n+m) z
  have hi : Integrable G := hs.integrable _ _
  have hp := append_preserves n m
  have hi' := hp.integrable_comp_of_integrable hi
  have hm : Integrable G (Measure.map (fun z : (Fin n → R3) × (Fin m → R3) =>
      Fin.append z.1 z.2) volume) := by rw [hp.map_eq]; exact hi
  have ha := integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hp.map_eq] at ha
  change (∫ z, G z) = _
  rw [ha]
  refine (integral_prod _ hi').trans ?_
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [Function.comp_apply,G,weight,Fin.prod_univ_add,Fin.append_left,Fin.append_right,mul_assoc]

namespace Realizes
variable (h : Realizes Δ S V D R F)
include h

theorem pair_wave (hs : HasPointwiseCorrelations ν S) (hu : Nice u) (hv : Nice v) :
    ⟪wave V u,wave V v⟫_ℂ =
      (↑(∫ φ, poly v φ * poly (exteriorTests Δ hu) φ ∂ν) : ℂ) := by
  let _ : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
  rw [paired_integral hs,invert_weight,← integral_complex_ofReal,wave,← inner_conj_symm,
    ← integral_inner (h.weighted_int hs hu),← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [inner_conj_symm,wave,← integral_inner (h.weighted_int hs hv),← integral_const_mul,
    ← integral_const_mul,← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  by_cases hx : weight u x = 0
  · simp [weighted,hx]
  by_cases hy : weight v y = 0
  · simp [weighted,hy]
  rw [weighted,weighted,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    point_at V (hu.valid hx),point_at V (hv.valid hy),h.2.1]
  change _ * (_ * (↑(jacobianWeight Δ x * S (n+m) (Fin.append (J ∘ x) y)) : ℂ)) = _
  push_cast
  ring

end Realizes
end
end ConformalQFT.Radial
