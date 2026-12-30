import ConformalQFT.Kinetic

/-! Time reversal on the lattice and separation of the time angle from the
two spatial angles in the Fourier integral. -/

namespace ConformalQFT.Lattice
open Set MeasureTheory ConformalPhi4
open scoped Real

def mirror (z : Site) : Site := fun i => if i = 0 then -z i else z i

theorem mirror_involutive : Function.Involutive mirror := by
  intro z
  funext i
  simp only [mirror]
  split <;> simp

noncomputable section

/-- Change the sign of the time frequency. The change of variables for a
measurable equivalence applies for every exponent. -/
theorem mirror_coupling (s : ℝ) (z : Site) : coupling s (mirror z) = coupling s z := by
  let R := ConformalPhi4.refl (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have hr (p : R3) (i : Fin 3) : R p i = if i = 0 then -p i else p i := by
    unfold R
    rw [refl_apply]
    by_cases hi : i = 0
    · subst i
      simp [EuclideanSpace.inner_single_left]
      ring
    · simp [hi]
  have hz : R ⁻¹' zone = zone := by
    ext p
    simp only [mem_preimage, zone, mem_ofPred_eq, hr, apply_ite abs, abs_neg, ite_self]
  have hs (p : R3) : symbol (R p) = symbol p := by
    simp only [symbol, hr, apply_ite Real.cos, Real.cos_neg, ite_self]
  have he (p : R3) : (∑ i, R p i * (z i : ℝ)) = ∑ i, p i * (mirror z i : ℝ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hr, mirror]
    split <;> simp
  have h0 : mirror z = 0 ↔ z = 0 := by
    have h : mirror 0 = 0 := by funext i; simp [mirror]
    exact ⟨fun he => mirror_involutive.injective (he.trans h.symm), fun he => he.symm ▸ h⟩
  simp only [coupling, h0, kinetic]
  conv_rhs =>
    rw [← R.measurePreserving.setIntegral_preimage_emb R.toHomeomorph.measurableEmbedding _ zone, hz]
  simp only [hs, he]

namespace TimeResolvent

open private preimage_zone from ConformalQFT.KineticZone

abbrev planeMeasure : Measure (Fin 2 → ℝ) :=
  Measure.pi fun _ => (volume : Measure ℝ).restrict (Icc (-π) π)

def point (t : ℝ) (p : Fin 2 → ℝ) : R3 := WithLp.toLp 2 (Fin.cons t p)

/-- Fubini on the angular Brillouin zone, with the time integral innermost. -/
lemma slice {f : R3 → ℝ} (hf : IntegrableOn f zone) :
    Integrable (fun p => ∫ t in Icc (-π) π, f (point t p)) planeMeasure ∧
    (∫ p in zone, f p) = ∫ p, ∫ t in Icc (-π) π, f (point t p) ∂volume ∂planeMeasure := by
  let μ := (volume : Measure ℝ).restrict (Icc (-π) π)
  let E : ℝ × (Fin 2 → ℝ) ≃ᵐ (Fin 3 → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm
  have hE : MeasurePreserving E (μ.prod planeMeasure) (Measure.pi (fun _ => μ)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => μ) 0).symm _
  have hL := (PiLp.volume_preserving_toLp (Fin 3)).restrict_preimage zone_compact.measurableSet
  rw [preimage_zone, volume_pi, Measure.restrict_pi_pi] at hL
  have hp : MeasurePreserving (fun u : ℝ × (Fin 2 → ℝ) => point u.1 u.2)
      (μ.prod planeMeasure) (volume.restrict zone) := by
    have h := hL.comp hE
    have he (u : ℝ × (Fin 2 → ℝ)) : E u = Fin.cons u.1 u.2 := by
      simp only [E, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Equiv.coe_fn_mk, Fin.insertNth_zero, cast_eq]
    simpa only [Function.comp_def, he, point] using h
  have hi : Integrable (fun u : ℝ × (Fin 2 → ℝ) => f (point u.1 u.2)) (μ.prod planeMeasure) :=
    hp.integrable_comp_of_integrable hf
  refine ⟨hi.integral_prod_right, ?_⟩
  have he := integral_map hp.measurable.aemeasurable
    (show AEStronglyMeasurable f ((μ.prod planeMeasure).map
      (fun u : ℝ × (Fin 2 → ℝ) => point u.1 u.2)) by rw [hp.map_eq]; exact hf.1)
  rw [hp.map_eq] at he
  exact he.trans (integral_prod_symm _ hi)

end TimeResolvent
end
end ConformalQFT.Lattice
