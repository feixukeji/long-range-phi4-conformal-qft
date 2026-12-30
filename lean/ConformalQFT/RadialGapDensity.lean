import ConformalQFT.RadialGapMirrors

/-! Reduction to central point insertions. The bound on the complement of
the vacuum uses centered tuples. For the second bound we test even tuples
against two coordinate differences and allow arbitrary rotations. -/

namespace ConformalQFT.Radial
open MeasureTheory Set Filter Topology ConformalPhi4
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000

def Central (x : Tuple) : Prop := ∀ i, ‖x.x i‖ < 1/8

lemma central_rotate (A : R3 ≃ₗᵢ[ℝ] R3) {x : Tuple} (hx : Central x) :
    Central (rotate A x) := fun i => (A.norm_map _).trans_lt (hx i)

lemma central_shrink (x : Tuple) :
    ∃ s : ℝ, ∃ hs : 0 ≤ s, Central (shrink x _ (radius_mem hs)) := by
  refine ⟨Real.log 8, Real.log_nonneg (by norm_num), fun i => ?_⟩
  change ‖Real.exp (-Real.log 8) • x.x i‖ < 1/8
  rw [norm_smul_of_nonneg (Real.exp_pos _).le, Real.exp_neg, Real.exp_log (by norm_num)]
  exact (mul_lt_mul_of_pos_left (x.inside i).2 (by norm_num : (0:ℝ) < 8⁻¹)).trans_eq (by ring)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def centered (V : Tuple → H) (x : Tuple) :=
  V x - ⟪V empty, V x⟫_ℂ • V empty

def contrast (V : Tuple → H) (j : Fin 3) (x : Tuple) :=
  (V x - V (rotate (mirror 0) x)) -
    (V (rotate (mirror j) x) - V (rotate (mirror 0) (rotate (mirror j) x)))

variable [CompleteSpace H] {Δ : ℝ} {S : Moments} {V : Tuple → H} {D : ℝ → H →L[ℂ] H}
    {R : (R3 ≃ₗᵢ[ℝ] R3) → H ≃ₗᵢ[ℂ] H} {F : H ≃ₗᵢ[ℂ] H} {γ : ℝ}

namespace Realizes
variable (h : Realizes Δ S V D R F)
include h

lemma fast_orth (hg : 0 < γ) {v : H} (hv : ∀ w ∈ (h.fast hg)ᗮ, ⟪w,v⟫_ℂ = 0) :
    v ∈ h.fast hg := by
  have he : (h.fast hg)ᗮᗮ = h.fast hg := by
    rw [Submodule.orthogonal_orthogonal_eq_closure, (h.fast_closed hg).submodule_topologicalClosure_eq]
  exact (he ▸ (show v ∈ (h.fast hg)ᗮᗮ from hv) : v ∈ h.fast hg)

lemma centered_dense (hg : 0 < γ)
    (hc : ∀ x, Central x → centered V x ∈ h.fast hg)
    (v : H) (hv : vacuumOrthogonal (V empty) v) : v ∈ h.fast hg := by
  have hall (x : Tuple) : centered V x ∈ h.fast hg := by
    obtain ⟨s,hs,hx⟩ := central_shrink x
    apply h.fast_of_time hg hs
    have h₁ : ⟪V empty,V x⟫_ℂ =
        Real.exp (-s * Δ * x.n) • ⟪V empty,V (shrink x _ (radius_mem hs))⟫_ℂ := by
      rw [← inner_smul_right_eq_smul, ← h.on_tuple _ hs, ← ContinuousLinearMap.adjoint_inner_left,
        (h.adjoint _ hs).adjoint_eq, h.on_empty _ hs]
    unfold centered
    rw [map_sub, map_smul, h.on_empty _ hs, h.on_tuple _ hs, h₁, smul_assoc, ← smul_sub]
    exact (h.fast hg).smul_of_tower_mem _ (hc _ hx)
  refine h.fast_orth hg fun w hw => ?_
  have hw' : w = starRingEnd ℂ ⟪w,V empty⟫_ℂ • V empty := by
    refine ext_generators h.1 fun x => ?_
    have he := ((h.fast hg).mem_orthogonal' w).mp hw _ (hall x)
    rw [centered, inner_sub_right, inner_smul_right, sub_eq_zero] at he
    rw [inner_smul_left, starRingEnd_self_apply, mul_comm]
    exact he
  rw [hw', inner_smul_left, show ⟪V empty,v⟫_ℂ = 0 from hv, mul_zero]

private lemma contrast_all (hg : 0 < γ)
    (hc : ∀ j : Fin 3, j ≠ 0 → ∀ x : Tuple, Central x → Even x.n → contrast V j x ∈ h.fast hg)
    (j : Fin 3) (hj : j ≠ 0) (x : Tuple) (hx : Even x.n) : contrast V j x ∈ h.fast hg := by
  obtain ⟨s,hs,hx'⟩ := central_shrink x
  apply h.fast_of_time hg hs
  let y := shrink x _ (radius_mem hs)
  have he (A : R3 ≃ₗᵢ[ℝ] R3) (p : Tuple) :
      shrink (rotate A p) _ (radius_mem hs) = rotate A (shrink p _ (radius_mem hs)) := by
    unfold shrink rotate
    congr 1
    funext i
    simp
  have hk : D s (contrast V j x) = Real.exp (-s * Δ * x.n) • contrast V j y := by
    simp only [contrast, map_sub, h.on_tuple s hs, he, smul_sub, y]
    rfl
  rw [hk]
  exact (h.fast hg).smul_of_tower_mem _ (hc j hj y hx' hx)

lemma anisotropic_dense (hg : 0 < γ)
    (hc : ∀ j : Fin 3, j ≠ 0 → ∀ x : Tuple, Central x → Even x.n → contrast V j x ∈ h.fast hg)
    (v : H) (hv : anisotropic R F v) : v ∈ h.fast hg := by
  refine h.fast_orth hg fun w hw => ?_
  let K := h.fast hg
  have pull (T : H ≃ₗᵢ[ℂ] H) (ht : ∀ u ∈ K, T u ∈ K)
      (x : H) (hx : x ∈ Kᗮ) : T.symm x ∈ Kᗮ := by
    intro u hu
    rw [← T.inner_map_eq_flip]
    exact hx _ (ht u hu)
  let a := w + F.symm w
  let b := a + (R turn).symm a
  have ha : a ∈ Kᗮ := Kᗮ.add_mem hw (pull F (fun _ hx => h.fast_flip hg hx) _ hw)
  have hb : b ∈ Kᗮ := Kᗮ.add_mem ha
    (pull (R turn) (fun _ hx => h.fast_rotate hg hx _) _ ha)
  have hex (x : Tuple) : ⟪b,V x⟫_ℂ = ⟪a,V x⟫_ℂ + ⟪a,V (rotate turn x)⟫_ℂ := by
    rw [← h.2.2.2.1]
    unfold b
    rw [inner_add_left, LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm]
  have hturn (x : Tuple) : ⟪b,V (rotate turn x)⟫_ℂ = ⟪b,V x⟫_ℂ := by
    rw [hex, turn_turn, add_comm, ← hex]
  have hodd (x : Tuple) (hx : Odd x.n) : ⟪b,V x⟫_ℂ = 0 := by
    have h₁ (y : Tuple) (hy : Odd y.n) : ⟪a,V y⟫_ℂ = 0 := by
      unfold a
      rw [inner_add_left, LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm,
        h.2.2.1, hy.neg_one_pow, neg_one_smul, inner_neg_right, add_neg_cancel]
    rw [hex, h₁ x hx, h₁ (rotate turn x) hx, add_zero]
  have hrot : ∀ A : R3 ≃ₗᵢ[ℝ] R3, ∀ x, ⟪b,V (rotate A x)⟫_ℂ = ⟪b,V x⟫_ℂ := by
    refine invariant_of_differences (fun x => ⟪b,V x⟫_ℂ) hturn fun A j hj x => ?_
    rcases Nat.even_or_odd x.n with hx|hx
    · have hk := (K.mem_orthogonal' b).mp hb _
        (h.fast_rotate hg (h.contrast_all hg hc j hj x hx) A)
      simp only [contrast, map_sub, h.2.2.2.1, inner_sub_right] at hk
      exact sub_eq_zero.mp hk
    · rw [hodd (rotate A x) hx, hodd (rotate A (rotate (mirror 0) x)) hx,
        hodd (rotate A (rotate (mirror j) x)) hx,
        hodd (rotate A (rotate (mirror 0) (rotate (mirror j) x))) hx]
  have hi (A : R3 ≃ₗᵢ[ℝ] R3) : R A b = b := by
    apply (R A).symm.injective
    rw [LinearIsometryEquiv.symm_apply_apply]
    refine ext_generators h.1 fun x => ?_
    rw [LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm, h.2.2.2.1, hrot]
  have ht := hv.2.2 b (fun A _ => hi A)
  unfold b a at ht
  simp only [inner_add_left, LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm,
    hv.1, hv.2.1] at ht
  linear_combination ht / 4

end Realizes
end
end ConformalQFT.Radial
