import ConformalQFT.WightmanSpectrum

/-! Euclidean conformal covariance read from pairwise distances and
the image of one auxiliary point. Inversion about that point reduces
the comparison to a similarity of two finite configurations. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1450000
variable {n : ℕ} {x y : Sites n} {ν : Law} {Δ c : ℝ} {S : Moments}

private lemma match_inner (h : ∀ i j, ⟪x i,x j⟫_ℝ = ⟪y i,y j⟫_ℝ)
    (s : Finset (Fin n)) : ∃ U : R3 ≃ₗᵢ[ℝ] R3, ∀ i ∈ s, U (x i) = y i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨LinearIsometryEquiv.refl ℝ R3,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨U,hU⟩ := ih
    let R := (ℝ ∙ (U (x i)-y i))ᗮ.reflection
    have h₀ : ‖U (x i)‖ = ‖y i‖ := by
      rw [LinearIsometryEquiv.norm_map]
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,h]
    refine ⟨U.trans R,fun j hj => ?_⟩
    change R (U (x j)) = _
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact Submodule.reflection_sub h₀
    rw [hU _ hj]
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,inner_sub_left,
      ← hU j hj,U.inner_map_map,h,hU _ hj,sub_self]

lemma match_distances (h : ∀ i j, ‖x i-x j‖^2 = ‖y i-y j‖^2) :
    ∃ (U : R3 ≃ₗᵢ[ℝ] R3) (b : R3), ∀ i, U (x i)+b = y i := by
  cases isEmpty_or_nonempty (Fin n) with
  | inl h' => exact ⟨LinearIsometryEquiv.refl ℝ R3,0,fun i => isEmptyElim i⟩
  | inr h' =>
    obtain ⟨k⟩ := h'
    have hi (i j) : ⟪x i-x k,x j-x k⟫_ℝ = ⟪y i-y k,y j-y k⟫_ℝ := by
      have h' := h i j
      rw [← sub_sub_sub_cancel_right (x i) (x j) (x k),
        ← sub_sub_sub_cancel_right (y i) (y j) (y k),norm_sub_sq_real,
        norm_sub_sq_real (y i-y k) (y j-y k)] at h'
      linarith [h i k,h j k]
    obtain ⟨U,hU⟩ := match_inner (x := fun i => x i-x k) (y := fun i => y i-y k) hi Finset.univ
    refine ⟨U,y k-U (x k),fun i => ?_⟩
    have h' := hU i (Finset.mem_univ _)
    rw [map_sub] at h'
    rw [← add_sub_assoc,add_sub_right_comm,h',sub_add_cancel]

lemma similar_value (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hx : x ∈ Conf (Fin n) R3) (hp : 0 < c)
    (h : ∀ i j, ‖y i-y j‖^2 = c^2 * ‖x i-x j‖^2) :
    S n y = (∏ _ : Fin n, c^(-Δ)) * S n x := by
  obtain ⟨U,b,he⟩ := match_distances (x := fun i => c • x i) (y := y) (fun i j => by
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg hp.le,mul_pow,h])
  rw [← funext he,euclidean hi hc _ U b (fun i => c • x i)
    ((smul_right_injective R3 hp.ne').comp hx),Euclidean.scale hi hc _ _ hp _ hx,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,← Real.rpow_natCast (c^(-Δ)) n,
    ← Real.rpow_mul hp.le]
  rw [show -Δ*n = -(n*Δ) by ring]

lemma inversion_value (hg : GloballyConformal Δ S) (hx : x ∈ Conf (Fin n) R3)
    (hn : ∀ i, x i ≠ 0) :
    S n x = (∏ i, (‖x i‖^2)^(-Δ)) * S n (J ∘ x) := by
  have hmem : invPerm ∈ Mobius R3 := Subgroup.subset_closure (Or.inr rfl)
  have h (z : R3) (hz : z ≠ 0) : invPerm (z : OnePoint R3) =
      (((1:ℝ) • LinearIsometryEquiv.refl ℝ R3 (J (z-0)) + 0 : R3) : OnePoint R3) := by
    simp [invFun_coe hz]
  rw [hg _ _ hmem x (J ∘ x) hx (fun i => invFun_coe (hn i))]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have hd : (Module.finrank ℝ R3 : ℝ) ≠ 0 := by simp
  rw [absJac_inv zero_lt_one h (hn i),one_mul,sub_zero,← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity),mul_div_cancel₀ _ hd,Real.inv_rpow (by positivity),
    Real.rpow_neg (by positivity)]

lemma inverted_dist {a b : R3} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖J a-J b‖^2 = ‖a-b‖^2 / (‖a‖^2 * ‖b‖^2) := by
  rw [← dist_eq_norm,← dist_eq_norm,J_eq_inversion,J_eq_inversion,
    EuclideanGeometry.dist_inversion_inversion ha hb,dist_zero_right,dist_zero_right,one_pow,
    div_mul_eq_mul_div,one_mul,div_pow,mul_pow]

lemma distance_value (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hg : GloballyConformal Δ S) (hx : x ∈ Conf (Fin n) R3) (hn : ∀ i, x i ≠ 0)
    {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) (hp : 0 < c) (b : R3)
    (h₀ : ∀ i, ‖x i‖^2 = d i*c*‖y i-b‖^2)
    (h : ∀ i j, ‖x i-x j‖^2 = d i*d j*‖y i-y j‖^2) :
    S n x = (∏ i, d i^(-Δ)) * S n y := by
  let z (i : Fin n) := y i-b
  have hz : z ∈ Conf (Fin n) R3 := by
    intro i j he
    have h' := h i j
    rw [show y i = y j from sub_left_injective he,sub_self,norm_zero] at h'
    simp at h'
    exact hx (sub_eq_zero.mp h')
  have hne (i) : z i ≠ 0 := by
    intro he
    have h' := h₀ i
    rw [show y i-b = 0 from he,norm_zero] at h'
    simp [hn i] at h'
  have hs : S n z = S n y := by
    have h' := euclidean hi hc n (LinearIsometryEquiv.refl ℝ R3) b z hz
    simpa [z] using h'.symm
  have hh (i j) : ‖J (z i)-J (z j)‖^2 = c^2 * ‖J (x i)-J (x j)‖^2 := by
    rw [inverted_dist (hne i) (hne j),inverted_dist (hn i) (hn j),h,h₀,h₀]
    have h₁ := norm_pos_iff.mpr (hne i)
    have h₂ := norm_pos_iff.mpr (hne j)
    have hi' := hd i
    have hj' := hd j
    unfold z at *
    rw [sub_sub_sub_cancel_right]
    field_simp
  rw [inversion_value hg hx hn,← hs,inversion_value hg hz hne,
    similar_value hi hc (J_injective.comp hx) hp (y := J ∘ z) hh,← mul_assoc,← mul_assoc,
    ← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [h₀,mul_right_comm,Real.mul_rpow (mul_nonneg (hd i).le (sq_nonneg _)) hp.le,
    Real.mul_rpow (hd i).le (sq_nonneg _)]

end
end ConformalQFT.Spacetime.Wick
