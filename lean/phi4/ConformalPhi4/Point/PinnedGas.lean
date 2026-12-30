import ConformalPhi4.Point.ManyGas

/-! 互不接触的初始连通簇。每一簇只需一个在其并集上非零的标记。
先允许任意一个与各簇分离的外部孔洞。 -/
open Finset
namespace ConformalPhi4.Point.Labels
noncomputable section
open Flow Flow.FC Cluster Polymer Extraction Ins Classical Volume
set_option maxHeartbeats 1400000
variable {ι τ R : Type} [DecidableEq ι] [CommRing R]
  {s : Finset ι} {T : τ → τ → Prop}

theorem holes_pinned (hr : ∀ i, T i i) (hs : ∀ i j, T i j → T j i)
    (Λ : Finset τ) (v : τ → R) (w : ι → Finset τ → R) (X : ι → Finset τ) (c : ι → R)
    (hp : ∀ i ∈ s, (X i).Nonempty ∧ X i ⊆ Λ ∧ (∀ Y, Y ≠ X i → w i Y = 0) ∧
      w i (X i) = c i * ∏ a ∈ X i, v a)
    (ha : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Apart T (X i) (X j))
    (Y : Finset τ) (hy : ∀ i ∈ s, Apart T Y (X i)) :
    holes T Λ v 0 w s Y = (∏ i ∈ s, c i) * ∏ a ∈ Λ \ Y, v a := by
  induction s using Finset.induction_on generalizing Y with
  | empty =>
    have he : outside T Y (0 : Finset τ → R) = 0 := by ext; simp [outside]
    simp only [holes,Point.Labels.mixed,coeff_empty,corners,sum_empty,add_zero,
      prod_empty,one_mul,gOut_gas hr,he,gas_empty_activity]
  | @insert i s hi ih =>
    obtain ⟨⟨b,hb⟩,hX,ho,hv⟩ := hp i (mem_insert_self ..)
    have ht : At b (w i) := fun W hn => ho W (fun e => hn (e.symm ▸ hb))
    have hf := hy i (mem_insert_self ..)
    have he : X i ⊆ Λ \ Y := fun a h => mem_sdiff.mpr ⟨hX h,fun h' => hf _ h' _ h (hr _)⟩
    rw [holes_step hr hs Λ Y v 0 w ht hi,sum_eq_single_of_mem (X i)
      (mem_filter.mpr ⟨mem_powerset.mpr hX,hf⟩)]
    · have hd (j) (hj : j ∈ s) : Apart T (Y ∪ X i) (X j) := by
        intro a ha' b hb'
        rcases mem_union.mp ha' with ha'|ha'
        · exact hy j (mem_insert_of_mem hj) a ha' b hb'
        exact ha i (mem_insert_self ..) j (mem_insert_of_mem hj)
          (fun e => hi (e.symm ▸ hj)) a ha' b hb'
      rw [hv,ih (fun j hj => hp j (mem_insert_of_mem hj))
        (fun j hj k hk => ha j (mem_insert_of_mem hj) k (mem_insert_of_mem hk)) _ hd,
        prod_insert hi,← prod_sdiff (f := v) he,show (Λ \ Y) \ X i = Λ \ (Y ∪ X i) by ext; simp; tauto]
      ring
    exact fun Z _ hn => mul_eq_zero_of_left (ho Z hn) _

theorem pinned (hr : ∀ i, T i i) (hs : ∀ i j, T i j → T j i)
    (Λ : Finset τ) (v : τ → R) (w : ι → Finset τ → R) (X : ι → Finset τ) (c : ι → R)
    (hp : ∀ i ∈ s, (X i).Nonempty ∧ X i ⊆ Λ ∧ (∀ Y, Y ≠ X i → w i Y = 0) ∧
      w i (X i) = c i * ∏ a ∈ X i, v a)
    (ha : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Apart T (X i) (X j)) :
    Labels.mixed (gasOn T Λ v) 0 w s = (∏ i ∈ s, c i) * gasOn T Λ v 0 := by
  rw [← holes_empty,holes_pinned hr hs Λ v w X c hp ha ∅
    (by intro i hi a h; exact False.elim (notMem_empty _ h)),sdiff_empty,gas_empty_activity]

end
end ConformalPhi4.Point.Labels
