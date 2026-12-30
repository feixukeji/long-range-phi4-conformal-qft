import ConformalQFT.KernelRPApprox

/-! The reflected product of two monomials, expressed as a configuration integral. -/

open MeasureTheory ConformalPhi4
open scoped ComplexConjugate
namespace ConformalQFT.KernelRP
noncomputable section

variable {n m : ℕ} {ν : Law} {S : Moments}

abbrev Tuples (n : ℕ) := Fin n → R3

def glue (z : Tuples n × Tuples m) : Tuples (n+m) :=
  Fin.append (timePlane.θ ∘ z.1) z.2

private lemma theta_linear (x : R3) : timePlane.θ x = timePlane.linear x := by
  rw [Plane.θ, Plane.shift, show timePlane.offset = 0 from rfl]
  simp

lemma glue_preserves (n m : ℕ) :
    MeasurePreserving (glue (n := n) (m := m)) volume volume := by
  have hθ : MeasurePreserving (fun x : Tuples n => timePlane.θ ∘ x) volume volume := by
    have h : MeasurePreserving (fun x : Tuples n => fun i => timePlane.linear (x i))
        volume volume := volume_preserving_pi fun _ => timePlane.linear.measurePreserving
    simpa only [Function.comp_def, theta_linear] using h
  let e : Fin n ⊕ Fin m ≃ Fin (n+m) := finSumFinEquiv
  let u := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m => R3)).symm
  let v := MeasurableEquiv.piCongrLeft (fun _ => R3) e
  have hu : MeasurePreserving u volume volume :=
    volume_measurePreserving_sumPiEquivProdPi_symm _
  have hv : MeasurePreserving v volume volume := volume_measurePreserving_piCongrLeft _ e
  have he : (fun z : Tuples n × Tuples m => Fin.append z.1 z.2) = v ∘ u := by
    funext z l
    obtain ⟨i, rfl⟩ := e.surjective l
    rw [Function.comp_apply, show v = MeasurableEquiv.piCongrLeft (fun _ => R3) e from rfl,
      MeasurableEquiv.piCongrLeft_apply_apply]
    cases i with
    | inl i => exact Fin.append_left _ _ _
    | inr i => exact Fin.append_right _ _ _
  have ha : MeasurePreserving (fun z : Tuples n × Tuples m => Fin.append z.1 z.2) volume volume :=
    he.symm ▸ hv.comp hu
  exact ha.comp (hθ.prod (MeasurePreserving.id (volume : Measure (Tuples m))))

lemma norm_glue_le (z : Tuples n × Tuples m) :
    ‖glue z‖ ≤ max ‖z.1‖ ‖z.2‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  cases i using Fin.addCases with
  | left i =>
    rw [glue, Fin.append_left, Function.comp_apply, theta_linear, LinearIsometryEquiv.norm_map]
    exact (norm_le_pi_norm z.1 i).trans (le_max_left _ _)
  | right i =>
    rw [glue, Fin.append_right]
    exact (norm_le_pi_norm z.2 i).trans (le_max_right _ _)

def monomial (f : Fin n → SideTest) (φ : Config) : ℂ :=
  (↑(∏ i, φ (f i).val : ℝ) : ℂ)

lemma monomial_local (f : Fin n → SideTest) :
    Measurable[localSigma timePlane.side] (monomial f) := by
  let : MeasurableSpace Config := localSigma timePlane.side
  have he (i : Fin n) : Measurable (fun φ : Config => φ (f i).val) :=
    Measurable.comp (measurable_pi_apply (f i))
      (comap_measurable (fun φ : Config => fun g : SideTest => φ g.val))
  exact Complex.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ => he i)

lemma monomial_memLp (hs : HasPointwiseCorrelations ν S) (f : Fin n → SideTest) :
    MemLp (monomial f) 2 ν := by
  have hc : Continuous (monomial f) := Complex.continuous_ofReal.comp
    (continuous_finsetProd _ fun i _ => FieldBorel.cont_ev (f i).val)
  refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr ?_
  let g := fun i => (f i).val
  refine (hs.integrable_moment (n+n) (Fin.append g g)).congr (ae_of_all _ fun φ => ?_)
  simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, g, monomial,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [sq]

def integrand (S : Moments) (F : Tuples n → ℂ) (G : Tuples m → ℂ)
    (z : Tuples n × Tuples m) : ℂ :=
  conj (F z.1) * G z.2 * (S (n+m) (glue z) : ℂ)

def ctensor (f : Fin n → SideTest) (x : Tuples n) : ℂ := tensor f x

lemma monomial_pair (hs : HasPointwiseCorrelations ν S)
    (f : Fin n → SideTest) (g : Fin m → SideTest) :
    Integrable (integrand S (ctensor f) (ctensor g)) ∧
    form ν timePlane.reflect (monomial f) (monomial g) =
      ∫ z, integrand S (ctensor f) (ctensor g) z := by
  let t := Fin.append (fun i => timePlane.test (f i).val) (fun j => (g j).val)
  let D (x : Tuples (n+m)) : ℝ := (∏ i, t i (x i)) * S (n+m) x
  have hi : Integrable D := hs.integrable (n+m) t
  have hd : integrand S (ctensor f) (ctensor g) = fun z => (D (glue z) : ℂ) := by
    funext z
    simp only [D, t, integrand, ctensor, tensor, Fin.prod_univ_add, glue,
      Fin.append_left, Fin.append_right, Function.comp_apply, Plane.test_apply,
      timePlane.involutive _, Complex.conj_ofReal, Complex.ofReal_mul]
  have hm (φ : Config) :
      conj (monomial f (timePlane.reflect φ)) * monomial g φ =
      (↑(∏ i, φ (t i) : ℝ) : ℂ) := by
    simp only [monomial, Complex.conj_ofReal, t, Fin.prod_univ_add, Fin.append_left,
      Fin.append_right, Complex.ofReal_mul]
    rfl
  have hp := glue_preserves n m
  rw [hd]
  refine ⟨(hp.integrable_comp_of_integrable hi).ofReal, ?_⟩
  have hi' : Integrable D (Measure.map (glue (n := n) (m := m)) volume) := by
    rw [hp.map_eq]; exact hi
  have hmap := integral_map hp.measurable.aemeasurable hi'.aestronglyMeasurable
  rw [hp.map_eq] at hmap
  unfold form
  simp_rw [hm]
  rw [integral_complex_ofReal, integral_complex_ofReal, hs.moment, ← hmap]

end
end ConformalQFT.KernelRP
