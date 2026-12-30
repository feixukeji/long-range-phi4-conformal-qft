import ConformalQFT.Susceptibility
import ConformalQFT.SpinTransfer

/-! Comparison of finite linear combinations of spins with a single translated
nonnegative test, using nonnegativity of the uncentered two-point function. -/

open MeasureTheory ConformalPhi4 Filter Topology
namespace ConformalQFT.Lattice.SpinScaling
open private Susceptibility.translated_pair from ConformalQFT.SusceptibilityBound
noncomputable section

variable {π : State} {Λ : ℝ}

def sumAt (E : Finset Site) (b : Site → ℝ) (σ : Spin) := ∑ z ∈ E, b z * σ z

private lemma second
    (hs : ∀ a : Site, MeasurePreserving (fun σ : Spin => fun z => σ (z+a)) π π)
    (hp : PairMoments π) (E : Finset Site) (b : Site → ℝ) :
    Integrable (fun σ => (sumAt E b σ)^2) π ∧
      (∫ σ, (sumAt E b σ)^2 ∂π) = ∑ x ∈ E, ∑ y ∈ E, b x * b y * pair π (y-x) := by
  let F (x y : Site) (σ : Spin) := b x * b y * (σ x * σ y)
  have hi (x y) : Integrable (F x y) π :=
    (Susceptibility.translated_pair hs hp x y).1.const_mul _
  have hj (x) : Integrable (fun σ => ∑ y ∈ E, F x y σ) π :=
    integrable_finsetSum _ fun y _ => hi x y
  have he (σ : Spin) : (sumAt E b σ)^2 = ∑ x ∈ E, ∑ y ∈ E, F x y σ := by
    rw [sumAt, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..
  simp_rw [he]
  refine ⟨integrable_finsetSum _ fun x _ => hj x, ?_⟩
  rw [integral_finsetSum _ fun x _ => hj x]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => hi x y]
  exact Finset.sum_congr rfl fun y _ => by
    unfold F
    rw [integral_const_mul, (Susceptibility.translated_pair hs hp x y).2]

private lemma compare
    (hs : ∀ a : Site, MeasurePreserving (fun σ : Spin => fun z => σ (z+a)) π π)
    (hp : PairMoments π) {E F : Finset Site} (hEF : E ⊆ F) {b B : Site → ℝ}
    (hb : ∀ z, |b z| ≤ B z) :
    (∫ σ, (sumAt E b σ)^2 ∂π) ≤ ∫ σ, (sumAt F B σ)^2 ∂π := by
  have hn (x y) : 0 ≤ B x * B y * pair π (y-x) :=
    mul_nonneg (mul_nonneg ((abs_nonneg _).trans (hb x)) ((abs_nonneg _).trans (hb y))) (hp _).2
  rw [(second hs hp E b).2, (second hs hp F B).2]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hEF
    (fun x _ _ => Finset.sum_nonneg fun y _ => hn x y))
  refine Finset.sum_le_sum fun x _ => le_trans ?_
    (Finset.sum_le_sum_of_subset_of_nonneg hEF (fun y _ _ => hn x y))
  refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans ?_) (hp _).2
  rw [abs_mul]
  exact mul_le_mul (hb _) (hb _) (abs_nonneg _) ((abs_nonneg _).trans (hb _))

lemma compare_sample
    (hs : ∀ a : Site, MeasurePreserving (fun σ : Spin => fun z => σ (z+a)) π π)
    (hp : PairMoments π) (Δ : ℝ) (hΛ : 0 < Λ) (E : Finset Site)
    (f : Test) (hf : HasCompactSupport f) (a : Site) (M : ℝ) (b : Site → ℝ)
    (hb : ∀ z, |b z| ≤ M * (Λ^(Δ-3) * f (Λ⁻¹ • embed (z-a)))) :
    Integrable (fun σ => (sumAt E b σ)^2) π ∧
    (∫ σ, (sumAt E b σ)^2 ∂π) ≤ M^2 * ∫ σ, (sampled Δ Λ f σ)^2 ∂π := by
  obtain ⟨n,hn⟩ := sample_finite hΛ hf
  let F := E ∪ (ball n).image (· + a)
  let B (z : Site) := M * (Λ^(Δ-3) * f (Λ⁻¹ • embed (z-a)))
  let τ (σ : Spin) (z : Site) := σ (z+a)
  have he (σ : Spin) : sumAt F B σ = M * sampled Δ Λ f (τ σ) := by
    unfold sampled
    rw [← (Equiv.subRight a).tsum_eq, tsum_eq_sum (s := F)]
    · rw [sumAt, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      change B z * σ z = M * (Λ^(Δ-3) * σ (z-a+a) * f (Λ⁻¹ • embed (z-a)))
      rw [sub_add_cancel]
      unfold B; ring
    · intro z hz
      have hz' : f (Λ⁻¹ • embed (z-a)) = 0 := by
        by_contra h
        exact hz (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z-a,hn _ h,sub_add_cancel _ _⟩))
      change Λ^(Δ-3) * τ σ (z-a) * f (Λ⁻¹ • embed (z-a)) = 0
      rw [hz', mul_zero]
  refine ⟨(second hs hp E b).1, (compare hs hp (F := F) (Finset.subset_union_left) hb).trans_eq ?_⟩
  have ht : MeasurePreserving τ π π := hs a
  have hmap := integral_map (μ := π) (f := fun σ => (sampled Δ Λ f σ)^2) ht.measurable.aemeasurable
    ((sample_continuous Δ hΛ hf).pow 2).aestronglyMeasurable
  rw [ht.map_eq] at hmap
  change (∫ σ, (sumAt F B σ)^2 ∂π) = _
  simp_rw [he, mul_pow, integral_const_mul]
  exact congrArg (M^2 * ·) hmap.symm

lemma first_moment [IsProbabilityMeasure π] {F : Spin → ℝ} {C : ℝ}
    (hm : Measurable F) (hi : Integrable (fun σ => (F σ)^2) π)
    (hb : (∫ σ, (F σ)^2 ∂π) ≤ C) :
    Integrable (fun σ => |F σ|) π ∧ (∫ σ, |F σ| ∂π) ≤ 1 + C := by
  have hj : Integrable (fun _ => (1:ℝ)) π := integrable_const _
  have hle (σ) : |F σ| ≤ 1 + (F σ)^2 := by
    nlinarith [sq_nonneg (|F σ|-1), sq_abs (F σ)]
  have h : Integrable (fun σ => |F σ|) π := (hj.add hi).mono' hm.abs.aestronglyMeasurable
    (ae_of_all _ fun σ => by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hle σ)
  refine ⟨h, (integral_mono h (hj.add hi) hle).trans ?_⟩
  simp only [Pi.add_apply, integral_add hj hi, integral_const, probReal_univ, one_smul]
  exact add_le_add_right hb _

end
end ConformalQFT.Lattice.SpinScaling
