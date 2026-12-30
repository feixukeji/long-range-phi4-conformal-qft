import ConformalQFT.RadialGapWave

/-! On smeared vectors the dilation and the coordinate reflections act
by the corresponding changes of test functions. -/
namespace ConformalQFT.Radial
open MeasureTheory Filter Topology Set ConformalPhi4
open scoped InnerProductSpace
open Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {n : ℕ} {x : Fin n → R3} {u : Fin n → Test} {t Δ : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ν : Law} {S : Moments} {V : Tuple → H} {D : ℝ → H →L[ℂ] H}
    {R : (R3 ≃ₗᵢ[ℝ] R3) → H ≃ₗᵢ[ℂ] H} {F : H ≃ₗᵢ[ℂ] H}

lemma Nice.reflect (hu : Nice u) (i : Fin 3) : Nice (mirrorTests i u) := by
  have h (j) (y : R3) (hy : y ∈ tsupport (mirrorTests i u j)) :
      mirror i y ∈ tsupport (u j) := tsupport_comp_subset_preimage (u j) (mirror i).continuous hy
  refine ⟨hu.1.mirror i,fun j hj => hu.2.1 j (by simpa using h j 0 hj),fun x hx => ?_⟩
  have hh := hu.2.2 (show (mirror i) ∘ x ∈ box u from fun j hj => h j _ (hx j hj))
  exact ⟨fun j l he => hh.1 (congrArg (mirror i) he),fun j => by
    simpa only [Function.comp_apply,LinearIsometryEquiv.norm_map] using hh.2 j⟩

lemma Nice.scaled (hu : Nice u) (Δ : ℝ) (ht : 0 ≤ t) : Nice (scaledTests Δ t u) := by
  let a := Real.exp (-t)
  have hp : 0 < a := Real.exp_pos _
  have h (j) (y : R3) (hy : y ∈ tsupport (scaledTests Δ t u j)) :
      a⁻¹ • y ∈ tsupport (u j) :=
    tsupport_comp_subset_preimage (u j) (continuous_const_smul (a⁻¹:ℝ))
      (tsupport_smul_subset_right (fun _ => a^(Δ-3)) (fun z => u j (a⁻¹ • z)) hy)
  refine ⟨hu.1.scale _ _,fun j hj => hu.2.1 j (by simpa using h j 0 hj),fun x hx => ?_⟩
  have hh := hu.2.2 (show (a⁻¹ • x) ∈ box u from fun j hj => h j _ (hx j hj))
  let z : Tuple := ⟨n,a⁻¹ • x,hh.1,hh.2⟩
  refine ⟨fun j l he => hh.1 (congrArg (a⁻¹ • ·) he),fun j => ?_⟩
  have hz : ‖a • (a⁻¹ • x j)‖ ∈ Ioo (0:ℝ) 1 := (shrink z _ (radius_mem ht)).inside j
  rwa [smul_inv_smul₀ hp.ne'] at hz

lemma weight_scaled (Δ t : ℝ) (u : Fin n → Test) (x : Fin n → R3) :
    weight (scaledTests Δ t u) (Real.exp (-t) • x) =
      ((Real.exp (-t))^(Δ-3))^n * weight u x := by
  simp only [weight,scaledTests,Abstract.scale_apply,Pi.smul_apply,
    inv_smul_smul₀ (Real.exp_pos _).ne',Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]

lemma volume_scale (Δ t : ℝ) (n : ℕ) :
    Real.exp (-t) ^ Module.finrank ℝ (Fin n → R3) * ((Real.exp (-t))^(Δ-3))^n =
      Real.exp (-t*Δ*n) := by
  have hd : Module.finrank ℝ (Fin n → R3) = n*3 := by simp [Module.finrank_pi_fintype]
  rw [hd,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,← Real.exp_nat_mul,
    ← Real.exp_nat_mul,← Real.exp_add]
  push_cast
  congr 1
  ring

namespace Realizes
variable (h : Realizes Δ S V D R F)
include h

lemma point_reflect (i : Fin 3) (hx : x ∈ interiorList n) :
    point V (mirror i ∘ x) = R (mirror i) (point V x) := by
  have hs : mirror i ∘ x ∈ interiorList n :=
    ⟨(mirror i).injective.comp hx.1,fun j => by simpa using hx.2 j⟩
  rw [point_at V hx,point_at V hs,h.2.2.2.1]
  rfl

lemma wave_reflect (hs : HasPointwiseCorrelations ν S) (hu : Nice u) (i : Fin 3) :
    wave V (mirrorTests i u) = R (mirror i) (wave V u) := by
  let _ : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
  let T := (R (mirror i)).toContinuousLinearEquiv.toContinuousLinearMap
  let W := weighted V (mirrorTests i u)
  let B := fun x : Fin n → R3 => mirror i ∘ x
  have hb : MeasurePreserving B volume volume :=
    volume_preserving_pi fun _ => (mirror i).measurePreserving
  have hW : Integrable W (Measure.map B volume) := by
    rw [hb.map_eq]; exact h.weighted_int hs (hu.reflect i)
  have he := integral_map hb.measurable.aemeasurable hW.aestronglyMeasurable
  rw [hb.map_eq] at he
  change (∫ x, W x) = T (∫ x, weighted V u x)
  rw [he,← T.integral_comp_comm (h.weighted_int hs hu)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hw : weight (mirrorTests i u) (B x) = weight u x := by
    simp only [weight,mirrorTests,Mark.reflTest,B,Function.comp_apply,Point.pull_apply,
      Mark.reflect_twice]
  change (weight (mirrorTests i u) (B x) : ℂ) • point V (B x) = T ((weight u x : ℂ) • point V x)
  rw [hw,map_smul]
  by_cases hx : weight u x = 0
  · simp [hx]
  exact congrArg ((weight u x : ℂ) • ·) (h.point_reflect i (hu.valid hx))

lemma wave_scaled (hs : HasPointwiseCorrelations ν S) (hu : Nice u) (ht : 0 ≤ t) :
    wave V (scaledTests Δ t u) = D t (wave V u) := by
  let _ : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
  let a := Real.exp (-t)
  let d := Module.finrank ℝ (Fin n → R3)
  let W := weighted V (scaledTests Δ t u)
  have ha : 0 < a := Real.exp_pos _
  have he : (∫ y, W y) = a^d • ∫ x, W (a • x) := by
    rw [Measure.integral_comp_smul_of_nonneg volume W a (hR := ha.le)]
    exact (smul_inv_smul₀ (pow_pos ha d).ne' _).symm
  change (∫ y, W y) = D t (∫ x, weighted V u x)
  rw [he,← integral_smul,← (D t).integral_comp_comm (h.weighted_int hs hu)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change a^d • ((weight (scaledTests Δ t u) (Real.exp (-t) • x) : ℂ) • point V (a • x)) =
    D t ((weight u x : ℂ) • point V x)
  rw [weight_scaled,map_smul]
  by_cases hx : weight u x = 0
  · simp [hx]
  have h₁ := hu.valid hx
  let z : Tuple := ⟨n,x,h₁.1,h₁.2⟩
  have h₂ : a • x ∈ interiorList n :=
    ⟨(shrink z _ (radius_mem ht)).distinct,(shrink z _ (radius_mem ht)).inside⟩
  rw [point_at V h₁,point_at V h₂,h.on_tuple _ ht]
  change a^d • ((↑(((a^(Δ-3))^n)*weight u x) : ℂ) • V (shrink z _ (radius_mem ht))) =
    (weight u x : ℂ) • Real.exp (-t*Δ*n) • V (shrink z _ (radius_mem ht))
  rw [← volume_scale Δ t n,Complex.ofReal_mul,mul_smul,mul_smul]
  simp only [a,d,Complex.coe_smul]
  rw [smul_comm (weight u x),smul_comm (weight u x)]

end Realizes
end
end ConformalQFT.Radial
