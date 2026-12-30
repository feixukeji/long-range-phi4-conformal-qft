import ConformalQFT.Definitions
import ConformalPhi4.MeasureLevel

/-! OS E1 and E3 on the configuration space. We use the product-test argument
of `ScalingLimitData.wardData` with just the finite-dimensional laws. -/

open ConformalPhi4 MeasureTheory Set Filter

namespace ConformalQFT

namespace Euclidean
variable {ν : Law} {S : Moments} {Δ : ℝ}

private lemma translation (hi : IsScaleInvariantField Δ ν) (hs : HasPointwiseCorrelations ν S)
    (n : ℕ) (b : R3) (x : Fin n → R3) (hx : x ∈ Conf (Fin n) R3) :
    S n (fun i => x i + b) = S n x := by
  refine eq_of_prodTest isOpen_conf (T₁ := fun x => S n fun i => x i + b)
    (T₂ := S n) ?_ (hs.cont n) ?_ hx
  · refine (hs.cont n).comp (Continuous.continuousOn (by fun_prop)) fun y hy i j hij => ?_
    exact hy (add_right_cancel hij)
  intro f hf
  have hg : IsProdTest univ fun i (t : R3) => f i (t - b) :=
    ⟨fun i => (hf.smooth i).comp (contDiff_id.sub contDiff_const),
      fun i => (hf.compact i).comp_homeomorph (Homeomorph.subRight b), subset_univ _⟩
  have h := ScalingLimitData.integral_eq hs
    (hi.transl b n hf.schwartz hg.schwartz fun i x => rfl)
  simp only [IsProdTest.schwartz_apply] at h
  rw [show (∫ x, prodFun f x * S n x) = _ from h.symm]
  rw [← integral_add_right_eq_self (fun x : Fin n → R3 => (∏ i, f i (x i - b)) * S n x)
    (fun _ => b)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [prodFun, Pi.add_apply, add_sub_cancel_right]
  rfl

private lemma orthogonal (hi : IsScaleInvariantField Δ ν) (hs : HasPointwiseCorrelations ν S)
    (n : ℕ) (A : R3 ≃ₗᵢ[ℝ] R3) (x : Fin n → R3) (hx : x ∈ Conf (Fin n) R3) :
    S n (fun i => A (x i)) = S n x := by
  refine eq_of_prodTest isOpen_conf (T₁ := fun x => S n fun i => A (x i))
    (T₂ := S n) ?_ (hs.cont n) ?_ hx
  · refine (hs.cont n).comp (Continuous.continuousOn ?_) fun y hy => A.injective.comp hy
    exact continuous_pi fun i => A.continuous.comp (continuous_apply i)
  intro f hf
  have hg : IsProdTest univ fun i (t : R3) => f i (A.symm t) :=
    ⟨fun i => (hf.smooth i).comp A.symm.contDiff,
      fun i => (hf.compact i).comp_homeomorph A.symm.toHomeomorph, subset_univ _⟩
  have h := ScalingLimitData.integral_eq hs
    (hi.rot A.symm n hf.schwartz hg.schwartz fun i x => rfl)
  simp only [IsProdTest.schwartz_apply] at h
  rw [show (∫ x, prodFun f x * S n x) = _ from h.symm]
  have hmp : MeasurePreserving (fun x : Fin n → R3 => fun i => A (x i)) volume volume :=
    volume_preserving_pi fun _ => A.measurePreserving
  have hme : MeasurableEmbedding (fun x : Fin n → R3 => fun i => A (x i)) :=
    (Homeomorph.piCongrRight fun _ : Fin n => A.toHomeomorph).measurableEmbedding
  rw [← hmp.integral_comp hme fun x : Fin n → R3 => (∏ i, f i (A.symm (x i))) * S n x]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [prodFun]

/-- Dilation covariance on distinct points, for any order. -/
theorem scale (hi : IsScaleInvariantField Δ ν) (hs : HasPointwiseCorrelations ν S)
    (n : ℕ) (r : ℝ) (hr : 0 < r) (x : Fin n → R3) (hx : x ∈ Conf (Fin n) R3) :
    S n (fun i => r • x i) = r ^ (-(n * Δ)) * S n x := by
  refine eq_of_prodTest isOpen_conf (T₁ := fun x => S n fun i => r • x i)
    (T₂ := fun x => r ^ (-(n * Δ)) * S n x) ?_ (continuousOn_const.mul (hs.cont n)) ?_ hx
  · refine (hs.cont n).comp (Continuous.continuousOn (by fun_prop)) fun y hy => ?_
    exact (smul_right_injective R3 hr.ne').comp hy
  intro f hf
  set d := Module.finrank ℝ R3 with hd
  have hg : IsProdTest univ fun i (t : R3) => r ^ (Δ - d) * f i (r⁻¹ • t) :=
    ⟨fun i => contDiff_const.mul ((hf.smooth i).comp (contDiff_id.const_smul r⁻¹)),
      fun i => ((hf.compact i).comp_homeomorph
        (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))).mul_left, subset_univ _⟩
  have h1 := ScalingLimitData.integral_eq hs
    (hi.scale r hr n hf.schwartz hg.schwartz fun i x => rfl)
  simp only [IsProdTest.schwartz_apply, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, mul_assoc] at h1
  rw [integral_const_mul] at h1
  have h2 := Measure.integral_comp_smul (volume : Measure (Fin n → R3))
    (fun x : Fin n → R3 => (∏ i, f i (r⁻¹ • x i)) * S n x) r
  have h3 : Module.finrank ℝ (Fin n → R3) = n * d := by
    simp [Module.finrank_pi_fintype, hd]
  have h4 : (∫ x : Fin n → R3, prodFun f x * S n fun i => r • x i) =
      ∫ x : Fin n → R3, (∏ i, f i (r⁻¹ • (r • x) i)) * S n (r • x) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [prodFun, Pi.smul_apply, inv_smul_smul₀ hr.ne']
    rfl
  have h5 : (∫ x, prodFun f x * (r ^ (-(n * Δ)) * S n x)) =
      r ^ (-(n * Δ)) * ∫ x, (∏ i, f i (x i)) * S n x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [prodFun]; ring
  rw [h4, h2, h5, ← h1, h3, abs_of_pos (by positivity), smul_eq_mul, ← mul_assoc]
  congr 1
  rw [← Real.rpow_natCast r (n * d), ← Real.rpow_neg hr.le, ← Real.rpow_natCast (r ^ (Δ - d)) n,
    ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
  congr 1
  push_cast; ring

end Euclidean

/-- OS E1: Euclidean invariance, including orientation-reversing isometries. -/
theorem euclidean {ν : Law} {S : Moments} {Δ : ℝ} (hi : IsScaleInvariantField Δ ν)
    (hs : HasPointwiseCorrelations ν S) (n : ℕ) (A : R3 ≃ₗᵢ[ℝ] R3) (b : R3)
    (x : Fin n → R3) (hx : x ∈ Conf (Fin n) R3) :
    S n (fun i => A (x i) + b) = S n x :=
  (Euclidean.translation hi hs n b (fun i => A (x i)) (A.injective.comp hx)).trans
    (Euclidean.orthogonal hi hs n A x hx)

/-- OS E3: permutation symmetry, obtained by reindexing product tests. -/
theorem symmetric {ν : Law} {S : Moments} (hs : HasPointwiseCorrelations ν S) (n : ℕ)
    (p : Equiv.Perm (Fin n)) (x : Fin n → R3) (hx : x ∈ Conf (Fin n) R3) :
    S n (x ∘ p) = S n x := by
  refine eq_of_prodTest isOpen_conf (T₁ := fun x => S n (x ∘ p)) (T₂ := S n)
    ?_ (hs.cont n) ?_ hx
  · refine (hs.cont n).comp (Continuous.continuousOn ?_) fun y hy =>
      Function.Injective.comp hy p.injective
    exact continuous_pi fun i => continuous_apply (p i)
  intro f hf
  have hp := MeasurePreserving.symm _ (volume_measurePreserving_piCongrLeft (fun _ => R3) p)
  calc
    _ = ∫ y : Fin n → R3, (∏ i, hf.schwartz (p i) (y i)) * S n y := by
      rw [← hp.integral_comp' fun y : Fin n → R3 => (∏ i, hf.schwartz (p i) (y i)) * S n y]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      exact congrArg (· * S n (y ∘ p)) (Equiv.prod_comp p fun i => f i (y i)).symm
    _ = ∫ φ, ∏ i, φ (hf.schwartz (p i)) ∂ν := (hs.moment n (hf.schwartz ∘ p)).symm
    _ = ∫ φ, ∏ i, φ (hf.schwartz i) ∂ν :=
      integral_congr_ae (Eventually.of_forall fun φ => Equiv.prod_comp p fun i => φ (hf.schwartz i))
    _ = _ := hs.moment n hf.schwartz

end ConformalQFT
