import ConformalPhi4.WardFluctuationRest

/-! Extraction with vanishing data is the identity on a connected polymer.
The proof also applies to complex activities without a marked support. -/
open Finset
namespace ConformalPhi4
noncomputable section
open Polymer Cluster Extraction Classical

theorem Extraction.extr_trivial {ι R : Type*} [CommRing R] (T : ι → ι → Prop)
    (Λ : Finset ι) (w : ι → R) (K : Finset ι → R) (S : Finset (Finset ι))
    {Y : Finset ι} (hy : Y ∈ polys Λ) :
    extr T Λ w K (fun _ _ => 1) (fun _ _ => 1) S Y = K Y := by
  have hKt (X) : Kt T w K (fun _ _ => 1) S X = K X := by
    rw [Kt,Jp,Extraction.act,sum_eq_zero,mul_zero,sub_zero]
    intro C hC
    obtain ⟨W,hW⟩ := (mem_filter.mp (mem_filter.mp hC).1).2.1
    exact prod_eq_zero hW (by simp [wt])
  unfold extr Extraction.act
  rw [sum_eq_single_of_mem {Sum.inl Y}]
  · let C : Finset (Finset ι ⊕ Finset ι) := {Sum.inl Y}
    have h₁ : C.toLeft = {Y} := by ext; simp [C]
    have h₂ : C.toRight = ∅ := by ext; simp [C]
    have ho : Valid T C := by
      unfold Valid
      rw [h₁,h₂]
      exact ⟨fun _ ha _ hb hn => False.elim (hn
        ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)),fun _ h => False.elim (notMem_empty _ h)⟩
    change term T w K _ _ S C = K Y
    rw [term,if_pos ho,h₁,h₂,prod_empty,prod_singleton,hKt]
    simp [C,supp,U,wt]
  · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
      (singleton_subset_iff.mpr (by simpa using hy)),Step.conn_singleton _ _⟩,
      by rw [supp,singleton_biUnion]; rfl⟩
  · intro C hC hn
    obtain ⟨ha,hY⟩ := mem_filter.mp hC
    have hc := (mem_filter.mp ha).2
    unfold term
    split_ifs with ho
    swap
    · rfl
    by_cases h : C.toRight.Nonempty
    · obtain ⟨W,hW⟩ := h
      rw [prod_eq_zero hW (by simp [wt]),mul_zero]
    exfalso
    obtain ⟨X|W,hX⟩ := hc.1
    swap
    · exact h ⟨W,mem_toRight.mpr hX⟩
    have he : {Sum.inl X} = C := by
      refine hc.2 _ (singleton_subset_iff.mpr hX) (singleton_nonempty _) ?_
      intro a ha b hb hne
      rw [mem_singleton] at ha hne
      subst a
      rcases b with Z|W
      · exact fun ht => ht.elim (fun h => hne h.symm) fun h =>
          h (ho.1 X (mem_toLeft.mpr hX) Z (mem_toLeft.mpr hb)
            (fun e => hne (congrArg Sum.inl e.symm)))
      · exact False.elim (h ⟨W,mem_toRight.mpr hb⟩)
    rw [← he,supp,singleton_biUnion] at hY
    exact hn (he.symm.trans (congrArg (fun X => ({Sum.inl X} : Finset (Finset ι ⊕ Finset ι))) hY))

namespace BMS
open Flow Flow.FC Tiling
variable {σ L : ℕ} {hσ : 2 ≤ σ} {Z : Finset Blk}

theorem extractionFor_zero (e : ℝ) (D : Cov) (g m : ℂ)
    (K : ∀ X, Activity σ hσ X) (hz : IsPoly L 1 Z) (φ : Field σ hσ Z) :
    extractionFor L e D g m K (fun _ _ => 0) (fun _ _ _ => 0) Z φ = K Z φ := by
  have h : Z ∈ polys (nb Z) := mem_polys.mpr ⟨self_nb Z,hz.1.1⟩
  simp only [extractionFor,if_pos hz,extractStep,add_zero,dite_eq_ite,ite_self,neg_zero,
    Complex.exp_zero,sum_const_zero,prod_const_one,inv_one,one_mul]
  rw [extr_trivial _ _ _ _ _ h,dif_pos (Subset.refl Z)]
  rfl

end BMS
end
end ConformalPhi4
