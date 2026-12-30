import ConformalPhi4.WardBulkKernel

/-! The translation symmetry of the two-body activity on the half-open
block partition. -/
open MeasureTheory Finset Filter
open scoped ENNReal
namespace ConformalPhi4.BMS.GridShift
noncomputable section
open Flow Flow.FC Tiling Classical
open MeasureTheory.Measure
open private cb_shift shift_cb_measurePreserving from ConformalPhi4.BMSExtractionSymmetry
set_option maxHeartbeats 1300000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} {a : Fin 3 → ℤ}

def back (a : Fin 3 → ℤ) : E3 ≃ᵐ E3 where
  toFun z := z - fun i => (a i:ℝ)
  invFun z := z + fun i => (a i:ℝ)
  left_inv z := sub_add_cancel _ _
  right_inv z := add_sub_cancel_right _ _
  measurable_toFun := measurable_id.sub_const _
  measurable_invFun := measurable_id.add_const _

lemma inj (a : Fin 3 → ℤ) : Function.Injective (translateBlock a) :=
  (blockTranslation a).injective

lemma poly (hL : 0 < L) (h : IsPoly L 0 X) (a : Fin 3 → ℤ) :
    IsPoly L 0 (X.image (translateBlock a)) := by
  refine ⟨⟨h.1.1.image _,?_⟩,?_⟩
  · intro S hs hn hc
    have h' := h.1.2 (X.filter fun b => translateBlock a b ∈ S) (filter_subset _ _) ?_ ?_
    · refine Subset.antisymm hs fun y hy => ?_
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      rw [← h'] at hx
      exact (mem_filter.mp hx).2
    · obtain ⟨y,hy⟩ := hn
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (hs hy)
      exact ⟨x,mem_filter.mpr ⟨hx,hy⟩⟩
    intro i hi j hj hn ht
    obtain ⟨hi,hs⟩ := mem_filter.mp hi
    refine hc _ hs _ (mem_image_of_mem _ hj) (fun hh => hn (mem_filter.mpr ⟨hj,hh⟩)) ?_
    have he := h.2 i hi
    have he' := h.2 j hj
    obtain ⟨i,x⟩ := i
    obtain ⟨j,y⟩ := j
    dsimp only at he he'
    subst i; subst j
    simpa only [translateBlock,tch_same hL,Lattice.Touch,Pi.add_apply,add_sub_add_right_eq_sub] using ht
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact h.2 j hj

lemma mem (a : Fin 3 → ℤ) (x : Blk) (z : E3) :
    z ∈ cb (translateBlock a x) ↔ back a z ∈ cb x := by
  rw [← cb_shift]
  rfl

def pair (a : Fin 3 → ℤ) := (back a).prodCongr (back a)

theorem pair_mp (a : Fin 3 → ℤ) (X : Finset Blk) :
    MeasurePreserving (pair a) (volume.restrict (tX (X.image (translateBlock a))))
      (volume.restrict (tX X)) := by
  have h : MeasurePreserving (back a) volume volume := by
    change MeasurePreserving (fun z : E3 => z - fun i => (a i:ℝ)) volume volume
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure E3)
      (-(fun i => (a i : ℝ)) : E3)
  have hp : MeasurePreserving (pair a) volume volume := by
    rw [volume_eq_prod]
    exact h.prod h
  have he : tX (X.image (translateBlock a)) = pair a ⁻¹' tX X := by
    ext z
    change z ∈ _ ↔ (back a z.1,back a z.2) ∈ tX X
    simp only [tX,Set.mem_setOf_eq,exists_mem_image,forall_mem_image,(inj a).eq_iff,mem]
  rw [he]
  exact hp.restrict_preimage (tX_meas _)

variable {φ : Field σ hσ X} {ψ : Field σ hσ (X.image (translateBlock a))}
  (h : RelatedFields (translateBlock a) (back a) (fun _ => 1) φ ψ)

lemma sum_shift {R : Type*} [AddCommMonoid R]
    (f : (X.image (translateBlock a)) → R) (g : X → R)
    (h : ∀ x : X, f ⟨_,mem_image_of_mem (translateBlock a) x.property⟩ = g x) :
    ∑ y, f y = ∑ x, g x := by
  symm
  refine sum_bij (fun x _ => ⟨_,mem_image_of_mem (translateBlock a) x.property⟩)
    (fun _ _ => mem_univ _) ?_ ?_ (fun x _ => (h x).symm)
  · exact fun _ _ _ _ he => Subtype.ext (inj a (congrArg Subtype.val he))
  · intro y _
    obtain ⟨x,hx,hxy⟩ := mem_image.mp y.property
    exact ⟨⟨x,hx⟩,mem_univ _,Subtype.ext hxy⟩

include h in
lemma trace (x : X) :
    fieldTrace ψ ⟨_,mem_image_of_mem (translateBlock a) x.property⟩ (zeroIndex 2)
      =ᵐ[volume.restrict (cb (translateBlock a x.val))]
        fun z => fieldTrace φ x (zeroIndex 2) (back a z) := by
  let y : X.image (translateBlock a) := ⟨_,mem_image_of_mem _ x.property⟩
  let b : {a // a ∈ mi σ} := ⟨(zeroIndex 2).val,mem_mi.mpr ((mem_mi.mp (zeroIndex 2).property).trans hσ)⟩
  have hT : MeasurePreserving (back a)
      (volume.restrict (cb y.val)) (volume.restrict (cb x.val)) := shift_cb_measurePreserving a x.val
  have h₁ := ((fieldHasTraces ψ).1 y (zeroIndex 2)).2
  have h₂ := h x y.property b
  have h₃ := hT.quasiMeasurePreserving.ae_eq ((fieldHasTraces φ).1 x (zeroIndex 2)).2
  filter_upwards [h₁,h₂,h₃] with z hz ht hq
  exact hz.trans (ht.trans ((one_mul _).trans hq.symm))

include h in
theorem value : fieldValue ψ =ᵐ[volume] fun z => fieldValue φ (back a z) := by
  have hh : ∀ᵐ z ∂(volume : Measure E3), ∀ x : X, z ∈ cb (translateBlock a x.val) →
      fieldTrace ψ ⟨_,mem_image_of_mem (translateBlock a) x.property⟩ (zeroIndex 2) z =
        fieldTrace φ x (zeroIndex 2) (back a z) :=
    ae_all_iff.mpr fun x => (ae_restrict_iff' (cb_meas _)).mp (trace h x)
  filter_upwards [hh] with z hz
  refine sum_shift _ _ fun x => ?_
  by_cases hm : z ∈ cb (translateBlock a x.val)
  · exact (Set.indicator_of_mem hm _).trans ((hz x hm).trans
      (Set.indicator_of_mem ((mem _ _ _).mp hm) _).symm)
  rw [Set.indicator_of_notMem hm,Set.indicator_of_notMem (mt (mem _ _ _).mpr hm)]

include h in
theorem potential_eq (g m : ℂ) (c : ℝ) :
    potential Set.univ g m c ψ = potential Set.univ g m c φ := by
  unfold potential
  simp only [Set.univ_inter]
  refine sum_shift _ _ fun x => ?_
  have hp : MeasurePreserving (back a) (volume.restrict (cb (translateBlock a x.val)))
      (volume.restrict (cb x.val)) := shift_cb_measurePreserving a x.val
  rw [← hp.map_eq,integral_map_equiv]
  apply integral_congr_ae
  filter_upwards [trace h x] with z hz
  simp only [hz]

end
end ConformalPhi4.BMS.GridShift
