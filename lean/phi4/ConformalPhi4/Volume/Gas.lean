import ConformalPhi4.WardMerge
import Mathlib.Tactic.FieldSimp

/-! Mark extraction by differences of full gases. The bare block weight at
the anchor need not vanish. Both the uncovered blocks and the closed holes
are treated as in §3. -/
open Finset
namespace ConformalPhi4.Volume
noncomputable section
open Polymer Extraction Ins Classical

variable {ι R : Type*} [CommRing R] {T : ι → ι → Prop} {x y : ι}
  {K H k k' w : Finset ι → R}

def At (x : ι) (k : Finset ι → R) : Prop := ∀ X, x ∉ X → k X = 0

variable (hr : ∀ i, T i i) (hs : ∀ i j, T i j → T j i)
include hr hs

theorem gas_sub (Λ : Finset ι) (v : ι → R) (h : At x (H-K)) :
    gasOn T Λ v H - gasOn T Λ v K = insertOne T Λ v K (H-K) := by
  have he (Y) (hy : x ∉ Y) : H Y = K Y := sub_eq_zero.mp (h _ hy)
  by_cases hx : x ∈ Λ
  swap
  · have eg : gasOn T Λ v H = gasOn T Λ v K := by
      refine sum_congr rfl fun A ha => congrArg (_ * ·) (prod_congr rfl fun Y hy => ?_)
      exact he _ (fun hxy => hx ((mem_fams.mp ha).1 Y hy hxy))
    rw [eg,sub_self]
    exact (sum_eq_zero fun X hX => mul_eq_zero_of_left
      (h _ (fun ht => hx (mem_powerset.mp hX ht))) _).symm
  let u := fun z => if z = x then (0:R) else v z
  have hu : u x = 0 := if_pos rfl
  have hv : gasOn T Λ v H - gasOn T Λ v K = gasOn T Λ u H - gasOn T Λ u K := by
    simp only [gasOn,← sum_sub_distrib,← mul_sub]
    refine sum_congr rfl fun A _ => ?_
    by_cases ha : x ∈ U A
    · exact congrArg (· * _) (prod_congr rfl fun i hi => (if_neg
        (fun (hix : i = x) => (mem_sdiff.mp hi).2 (hix.symm ▸ ha : i ∈ U A)) : u i = v i).symm)
    have e : ∏ Y ∈ A, H Y = ∏ Y ∈ A, K Y :=
      prod_congr rfl fun Y hy => he Y fun hxy => ha (mem_U.mpr ⟨_,hy,hxy⟩)
    rw [e,sub_self,mul_zero,mul_zero]
  rw [hv,gasOn_anchor hr hs hx hu,gasOn_anchor hr hs hx hu,← sum_sub_distrib]
  let S := (polys Λ).filter (fun X => x ∈ X)
  have hsub : S ⊆ Λ.powerset := (filter_subset _ _).trans (filter_subset _ _)
  refine Eq.trans (b := ∑ X ∈ S, (H-K) X * gOut T Λ v K X) ?_ (sum_subset hsub ?_)
  · refine sum_congr rfl fun X hX => ?_
    have hxX := (mem_filter.mp hX).2
    have eu : ∀ i ∈ Λ, i ∉ X → u i = v i :=
      fun i _ hn => if_neg fun (hi : i = x) => hn (hi.symm ▸ hxX)
    rw [gOut_congr (K' := K) hr eu (fun Y _ hd => he Y (disjoint_left.mp hd hxX)),
      gOut_congr (K' := K) hr eu (fun _ _ _ => rfl),Pi.sub_apply,sub_mul]
  · intro X hX hn
    refine mul_eq_zero_of_left (h X (fun hxX => hn ?_)) _
    exact mem_filter.mpr ⟨mem_polys.mpr ⟨mem_powerset.mp hX,⟨x,hxX⟩⟩,hxX⟩

theorem gas_add (Λ : Finset ι) (v : ι → R) (K : Finset ι → R) (h : At x k) :
    gasOn T Λ v (K+k) = gasOn T Λ v K + insertOne T Λ v K k := by
  have hh : At x (K+k-K) := by rwa [add_sub_cancel_left]
  have e := gas_sub hr hs Λ v hh
  rw [add_sub_cancel_left] at e
  exact sub_eq_iff_eq_add'.mp e

theorem hole_add (Λ Y : Finset ι) (v : ι → R) (K : Finset ι → R) (h : At x k) :
    gOut T Λ v (K+k) Y = gOut T Λ v K Y +
      ∑ X ∈ Λ.powerset.filter (Apart T Y), k X * gOut T Λ v K (Y ∪ X) := by
  have ho : At x (outside T Y k) := by
    intro X hx; simp [outside,h X hx]
  have he : outside T Y (K+k) = outside T Y K + outside T Y k := by
    funext X; by_cases ht : Apart T Y X <;> simp [outside,ht]
  rw [gOut_gas hr,gOut_gas hr,he,gas_add hr hs _ _ _ ho,insertOne]
  congr 1
  have hf : Λ.powerset.filter (Apart T Y) = (Λ \ Y).powerset.filter (Apart T Y) := by
    ext X
    simp only [mem_filter,mem_powerset]
    exact ⟨fun ⟨hx,ha⟩ => ⟨fun i hi => mem_sdiff.mpr ⟨hx hi,fun hy => ha _ hy _ hi (hr i)⟩,ha⟩,
      fun ⟨hx,ha⟩ => ⟨hx.trans sdiff_subset,ha⟩⟩
  rw [hf,sum_filter]
  refine sum_congr rfl fun X _ => ?_
  rw [outside,ite_mul,zero_mul,gOut_union hr]

theorem insert_add (Λ : Finset ι) (v : ι → R) (K k' : Finset ι → R) (h : At x k) :
    insertOne T Λ v (K+k) k' = insertOne T Λ v K k' + insertTwo T Λ v K k k' := by
  simp only [insertOne,insertTwo,hole_add hr hs Λ _ v K h,mul_add,sum_add_distrib]

/-- The cross coefficient is the disjoint pair plus the single merged mark.
This includes coincident coarse anchors. -/
theorem gas_cross (Λ : Finset ι) (v : ι → R) (K : Finset ι → R)
    (hk : At x k) (hk' : At y k') (hx : At x w) (hy : At y w) :
    gasOn T Λ v (K+k+k'+w) - gasOn T Λ v (K+k) - gasOn T Λ v (K+k') + gasOn T Λ v K =
      insertTwo T Λ v K k k' + insertOne T Λ v K w := by
  have hw : insertOne T Λ v (K+k+k') w = insertOne T Λ v K w := by
    refine sum_congr rfl fun X _ => ?_
    by_cases h : w X = 0
    · rw [h,zero_mul,zero_mul]
    have h₁ : x ∈ X := Classical.byContradiction fun hn => h (hx X hn)
    have h₂ : y ∈ X := Classical.byContradiction fun hn => h (hy X hn)
    refine congrArg (w X * ·) (gOut_congr hr (fun _ _ _ => rfl) fun Y _ hd => ?_)
    simp [hk _ (disjoint_left.mp hd h₁),hk' _ (disjoint_left.mp hd h₂)]
  rw [gas_add hr hs _ _ _ hx,hw,gas_add hr hs _ _ (K+k) hk',gas_add hr hs _ _ K hk',
    insert_add hr hs _ _ _ _ hk]
  ring

omit hr hs in
theorem pair_touch (Λ : Finset ι) (v : ι → R) (K : Finset ι → R)
    (hk : At x k) (hk' : At y k') (ht : T y x) : insertTwo T Λ v K k k' = 0 := by
  apply sum_eq_zero
  intro Y _
  by_cases hy : y ∈ Y
  · exact mul_eq_zero_of_right _ (sum_eq_zero fun X hx =>
      mul_eq_zero_of_left (hk X fun h => (mem_filter.mp hx).2 y hy x h ht) _)
  exact mul_eq_zero_of_left (hk' Y hy) _

omit hs in
theorem gas_vacuum {F : Type*} [Field F] (Λ : Finset ι) (v c : ι → F)
    (hc : ∀ i, c i ≠ 0) (H : Finset ι → F) :
    gasOn T Λ v H = (∏ i ∈ Λ, c i) * gasOn T Λ (fun i => (c i)⁻¹ * v i)
      (fun X => (∏ i ∈ X, c i)⁻¹ * H X) := by
  rw [gasOn,gasOn,mul_sum]
  refine sum_congr rfl fun A hA => ?_
  obtain ⟨ha,hf⟩ := mem_fams.mp hA
  have e : ∏ i ∈ Λ, c i = (∏ i ∈ Λ \ U A, c i) * ∏ Y ∈ A, ∏ i ∈ Y, c i := by
    rw [← prod_sdiff (U_sub ha)]
    exact congrArg (_ * ·) (wt_U hr c hf)
  have hn (Z : Finset ι) : ∏ i ∈ Z, c i ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => hc i)
  have hm : ∏ Y ∈ A, ∏ i ∈ Y, c i ≠ 0 := prod_ne_zero_iff.mpr (fun Y _ => hn Y)
  rw [e,prod_mul_distrib,prod_mul_distrib,prod_inv_distrib,prod_inv_distrib]
  field_simp [hn]

end
end ConformalPhi4.Volume
