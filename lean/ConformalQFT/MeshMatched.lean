import ConformalQFT.MeshProjection

/-! Matching the mesh subtraction on the continuous field space. The
constant and mixed probes use only the volume and first moments of each
block, so no connectivity assumption on the support is needed. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical BMS.Order.Linear Spatial Projection
open private BMS.Order.Linear.match_ray BMS.Order.Linear.extract_vals from ConformalPhi4.BMS.LinearMatch

noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

variable {σ M : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}
local notation "V" => BMS.Field σ hσ X
local notation "o" => Spatial.one σ hσ X

private def meshEval (M : ℕ) (X : Finset Blk) : (X → E3 → ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∑ x : X, (∑ z ∈ sites M x.val.pos, f x (Mesh.point M z).ofLp) / (M:ℂ)^3
  map_add' f g := by simp only [Pi.add_apply, Finset.sum_add_distrib, add_div]
  map_smul' c f := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]

private lemma meshEval_eq (hM : Odd M) {f g : X → E3 → ℂ}
    (he : ∀ x y, y ∈ Flow.FC.cube x.val.pos → f x y = g x y) :
    meshEval M X f = meshEval M X g := by
  refine Finset.sum_congr rfl fun x _ => congrArg (· / (M:ℂ)^3) ?_
  exact Finset.sum_congr rfl fun z hz => he x _ (cb_sub_cube (point_in_cb hM x.val hz))

private lemma meshEval_const (hM : Odd M) (c : ℂ) :
    meshEval M X (fun _ _ => c) = X.card * c := by
  have hn : (M:ℂ)^3 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hM.pos.ne')
  change (∑ x : X, (∑ _z ∈ sites M x.val.pos, c) / (M:ℂ)^3) = _
  simp only [Finset.sum_const, Mesh.volume hM, nsmul_eq_mul, Nat.cast_pow,
    mul_div_cancel_left₀ _ hn, Finset.card_univ, Fintype.card_coe]

private lemma meshEval_centered (hM : Odd M) (hX : X.Nonempty) (i : Fin 3) :
    meshEval M X (fun _ y => ((y i - bar X i : ℝ) : ℂ)) = 0 := by
  have hn : (M:ℂ)^3 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hM.pos.ne')
  have he (x : X) :
      (∑ z ∈ sites M x.val.pos, (((Mesh.point M z).ofLp i - bar X i : ℝ) : ℂ)) / (M:ℂ)^3 =
        (((x.val.pos i : ℝ) - bar X i : ℝ) : ℂ) := by
    have hb := congrArg (fun y : R3 => y.ofLp i) (barycenter hM x.val.pos)
    simp only [WithLp.ofLp_sum, Finset.sum_apply] at hb
    change (∑ z ∈ sites M x.val.pos, (Mesh.point M z).ofLp i) =
      (M:ℝ)^3 * (x.val.pos i : ℝ) at hb
    rw [← Complex.ofReal_sum, Finset.sum_sub_distrib, hb, Finset.sum_const, Mesh.volume hM,
      nsmul_eq_mul, Nat.cast_pow, ← mul_sub, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_natCast, mul_div_cancel_left₀ _ hn]
  change (∑ x : X, (∑ z ∈ sites M x.val.pos,
    (((Mesh.point M z).ofLp i - bar X i : ℝ) : ℂ)) / (M:ℂ)^3) = 0
  simp only [he]
  simp only [← Complex.ofReal_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  rw [Finset.sum_coe_sort X (fun x => (x.pos i : ℝ)), bar,
    mul_div_cancel₀ _ (by exact_mod_cast (Finset.card_pos.mpr hX).ne'), sub_self, Complex.ofReal_zero]

private def meshB₂ (M : ℕ) (a : Fin 6 → ℂ) (φ : V) :=
  meshEval M X (fun x => quad a x φ)

private def meshB₄ (M : ℕ) (a : Fin 6 → ℂ) (φ : V) :=
  meshEval M X (fun x => fourth a x φ)

private lemma meshRay (hM : Odd M) (a : Fin 6 → ℂ) (φ : V) (t : ℝ) :
    meshPoly M a (t • φ) = X.card * a 5 + t^2 • meshB₂ M a φ + t^4 • meshB₄ M a φ := by
  change meshEval M X (fun x => cell a x (t • φ)) = _
  refine (meshEval_eq hM (g := (fun _ _ => a 5) + ((t:ℂ)^2) • (fun x => quad a x φ) +
    ((t:ℂ)^4) • (fun x => fourth a x φ)) ?_).trans ?_
  · intro x y hy
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cell_split, quad, fourth,
      Fin.sum_univ_three, trace_scale t φ x _ hy, Complex.ofReal_mul]
    ring
  · simp only [map_add, map_smul, meshEval_const hM, smul_eq_mul, Complex.real_smul,
      Complex.ofReal_pow, meshB₂, meshB₄]

private lemma meshZero (hM : Odd M) (a : Fin 6 → ℂ) :
    meshPoly M a (0 : V) = X.card * a 5 := by
  simpa using meshRay hM a (0 : V) 0

lemma poly_even (hM : Odd M) (a : Fin 6 → ℂ) (φ : BMS.Field σ hσ X) :
    meshPoly M a (-φ) = meshPoly M a φ := by
  have h := meshRay hM a φ (-1)
  have h' := meshRay hM a φ 1
  norm_num at h h'
  exact h.trans h'.symm

lemma wick_poly (M : ℕ) (g m : ℂ) (b : ℝ) :
    meshPotential (hσ := hσ) (X := X) M ∅ g m b = meshPoly M (wick g m b) := by
  funext φ
  simp only [meshPotential, sampleSet, Finset.sdiff_empty, meshPoly]
  refine Finset.sum_congr rfl fun x _ => congrArg (· / (M:ℂ)^3) ?_
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [onsite, sampleValue, cell, extractionPolynomial, wick_cross, zero_mul,
    Finset.sum_const_zero, wick4, wick2, show wick g m b 0 = g from rfl,
    show wick g m b 1 = m - 6*g*b from rfl, show wick g m b 5 = 3*g*(b:ℂ)^2-m*b from rfl]
  norm_num
  ring

private lemma meshOne (hM : Odd M) (a : Fin 6 → ℂ) :
    meshB₂ M a o = X.card * a 1 ∧ meshB₄ M a o = X.card * a 0 := by
  constructor
  · refine (meshEval_eq hM ?_).trans (meshEval_const hM (a 1))
    intro x y hy
    obtain ⟨hv, hg⟩ := one_eval (hσ := hσ) x hy
    simp [quad, hv, hg]
  · refine (meshEval_eq hM ?_).trans (meshEval_const hM (a 0))
    intro x y hy
    simp [fourth, (one_eval (hσ := hσ) x hy).1]

private lemma meshCross (hM : Odd M) (hX : X.Nonempty) (a : Fin 6 → ℂ) (i : Fin 3) :
    let u := Spatial.axis σ hσ X (bar X) i
    meshB₂ M a (o+u) - meshB₂ M a o - meshB₂ M a u = X.card * a (i.castAdd 3 + 2) := by
  intro u
  unfold meshB₂
  rw [← map_sub, ← map_sub]
  refine (meshEval_eq hM (X := X) (g := (2*a 1) • (fun (_ : X) (y : E3) => ((y i - bar X i : ℝ) : ℂ)) +
    (fun _ _ => a (i.castAdd 3 + 2))) ?_).trans ?_
  · intro x y hy
    obtain ⟨hv, hg⟩ := one_eval (hσ := hσ) x hy
    have ht : fieldTrace u x (zeroIndex 2) y = y i - bar X i := by
      unfold u Spatial.axis
      rw [trace_restrictSmooth _ _ _ hy, show (zeroIndex 2).val = 0 from rfl, pa_zero, crdF_apply]
    have ht' (j) : fieldTrace u x (first j) y = if j = i then 1 else 0 := by
      unfold u Spatial.axis
      rw [trace_restrictSmooth _ _ _ hy, first, pa_single, pd_crd, cst_apply]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, quad,
      trace_sum o u x _ hy, hv, hg, ht, ht', zero_add, Complex.ofReal_zero, mul_zero,
      Finset.sum_const_zero, Complex.ofReal_one, Complex.ofReal_add, apply_ite Complex.ofReal,
      mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  · rw [map_add, map_smul, meshEval_centered hM hX, smul_zero, zero_add, meshEval_const hM]

private def meshCorrection (M : ℕ) (a v : Fin 6 → ℂ) (φ : V) :=
  meshPoly M a φ * Complex.exp (-meshPoly M v φ)

private lemma diagCorrection (hM : Odd M) (a v : Fin 6 → ℂ)
    (hs : ContDiff ℝ 9 (meshCorrection (hσ := hσ) (X := X) M a v)) (φ : V) :
    diag 2 (meshCorrection M a v) φ =
      (2*meshB₂ M a φ - X.card*a 5*(2*meshB₂ M v φ))*Complex.exp (-(X.card*v 5)) ∧
    diag 4 (meshCorrection M a v) φ =
      (24*meshB₄ M a φ - 6*(2*meshB₂ M a φ)*(2*meshB₂ M v φ) +
        X.card*a 5*(3*(2*meshB₂ M v φ)^2 - 24*meshB₄ M v φ))*Complex.exp (-(X.card*v 5)) := by
  rw [diag_line hs (by decide : 2 ≤ 9), diag_line hs (by decide : 4 ≤ 9)]
  simp only [meshCorrection, meshRay hM]
  exact BMS.Order.Linear.match_ray ..

theorem matched (hM : Odd M) (hX : X.Nonempty) (g m : ℂ) (b : ℝ) {f : BMS.Field σ hσ X → ℂ}
    (hf : ContDiff ℝ 9 f)
    (hc : ContDiff ℝ 9 (fun φ : BMS.Field σ hσ X =>
      meshPoly M (extract X g m b f) φ * Complex.exp (-meshPotential M ∅ g m b φ))) :
    flat (bar X) (fun φ => f φ - meshPoly M (extract X g m b f) φ * Complex.exp (-meshPotential M ∅ g m b φ)) := by
  rw [wick_poly] at hc ⊢
  let a := extract X g m b f
  let v := wick g m b
  let k : ℂ := X.card
  let E := Complex.exp (k*v 5)/k
  have hk : k ≠ 0 := by unfold k; exact_mod_cast (Finset.card_pos.mpr hX).ne'
  have hid : k * E * Complex.exp (-(k*v 5)) = 1 := by
    unfold E
    rw [mul_div_cancel₀ _ hk, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  let J := fun φ : V => f φ - meshCorrection M a v φ
  change ContDiff ℝ 9 (meshCorrection (hσ := hσ) (X := X) M a v) at hc
  have hj : ContDiff ℝ 9 J := hf.sub hc
  have he (j : ℕ) (hj' : j ≤ 9) (φ : V) :
      diag j J φ = diag j f φ - diag j (meshCorrection M a v) φ := by
    unfold Projection.diag J
    rw [fun_iteratedFDeriv_sub_apply (hf.of_le (by exact_mod_cast hj')).contDiffAt
      (hc.of_le (by exact_mod_cast hj')).contDiffAt, sub_apply]
  have h₂ (φ : V) : diag 2 J φ = diag 2 f φ -
      (2*meshB₂ M a φ - k*a 5*(2*meshB₂ M v φ))*Complex.exp (-(k*v 5)) := by
    rw [he _ (by decide), (diagCorrection hM a v hc φ).1]
  obtain ⟨h0, h2, h4, hc'⟩ := BMS.Order.Linear.extract_vals g m b f
  have ha := meshOne (hσ := hσ) (X := X) hM a
  have hv := meshOne (hσ := hσ) (X := X) hM v
  change a 5 = E * f 0 at h0
  change a 1 = E / 2 * (diag 2 f o + f 0 * (2*k*v 1)) at h2
  change a 0 = E / 24 * (diag 4 f o + 6 * diag 2 f o * (2*k*v 1) + f 0 * (24*k*v 0) +
    3*f 0*(2*k*v 1)^2) at h4
  change flat (bar X) J
  refine ⟨?_, ?_, fun i => ?_, ?_⟩
  · unfold J meshCorrection
    rw [meshZero hM, meshZero hM, h0]
    change f 0 - k*(E*f 0)*Complex.exp (-(k*v 5)) = 0
    linear_combination -f 0 * hid
  · rw [hess_diag, h₂, ha.1, hv.1, h2, h0]
    change diag 2 f o - (2*(k*_) - k*_*(2*(k*v 1)))*_ = 0
    linear_combination -diag 2 f o * hid
  · let y := Spatial.axis σ hσ X (bar X) i
    have hpol := polarization hj o y
    rw [h₂, h₂, h₂] at hpol
    have ha' := meshCross (hσ := hσ) hM hX a i
    have hv' := meshCross (hσ := hσ) hM hX v i
    change meshB₂ M a (o+y) - meshB₂ M a o - meshB₂ M a y = k * a (i.castAdd 3 + 2) at ha'
    change meshB₂ M v (o+y) - meshB₂ M v o - meshB₂ M v y = k * v (i.castAdd 3 + 2) at hv'
    have hmix : a (i.castAdd 3 + 2) = E * hess f o y := hc' i
    rw [hmix] at ha'
    rw [show v (i.castAdd 3 + 2) = 0 from wick_cross g m b i] at hv'
    change hess J o y = 0
    linear_combination (polarization hf o y - hpol)/2 -
      Complex.exp (-(k*v 5))*ha' + k*a 5*Complex.exp (-(k*v 5))*hv' - hess f o y*hid
  · change diag 4 J o = 0
    rw [he _ (by decide), (diagCorrection hM a v hc o).2, ha.1, ha.2, hv.1, hv.2, h4, h2, h0]
    unfold k at hid ⊢
    linear_combination -diag 4 f o * hid

end
end ConformalQFT.Lattice.Mesh
