import ConformalPhi4.InsGas

/-! 引理 9.5(b)。挖去第二个插入后，单位插入的等式与修正项。 -/
open Finset
namespace ConformalPhi4.Ins
open Polymer Extraction Classical
noncomputable section

variable {ι R : Type*} [CommRing R] {T : ι → ι → Prop} {Λ X Y B : Finset ι}

/-- 保留不接触 Y 的活动度。 -/
def outside (T : ι → ι → Prop) (Y : Finset ι) (K : Finset ι → R) (X : Finset ι) :=
  if Apart T Y X then K X else 0

private lemma off_prod (T : ι → ι → Prop) (Y : Finset ι) (K : Finset ι → R)
    (A : Finset (Finset ι)) :
    ∏ Z ∈ A, outside T Y K Z = if ∀ Z ∈ A, Apart T Y Z then ∏ Z ∈ A, K Z else 0 := by
  split_ifs with h
  · exact prod_congr rfl fun Z hz => if_pos (h Z hz)
  · push Not at h
    obtain ⟨Z,hz,hZ⟩ := h
    exact prod_eq_zero hz (if_neg hZ)

/-- 挖去 Y 即删去它的块，同时取消所有接触 Y 的活动度。 -/
theorem gOut_union (hr : ∀ i, T i i) (Λ Y X : Finset ι) (v : ι → R) (K : Finset ι → R) :
    gOut T Λ v K (Y ∪ X) = gOut T (Λ \ Y) v (outside T Y K) X := by
  unfold gOut
  simp only [off_prod,mul_ite,mul_zero,← sum_filter]
  refine sum_congr ?_ fun A _ => ?_
  · ext A
    simp only [mem_filter,mem_fams]
    constructor
    · rintro ⟨⟨hs,hf⟩,ha⟩
      have hy (Z) (hz : Z ∈ A) : Apart T Y Z :=
        apart_mono subset_union_left subset_rfl (ha Z hz)
      refine ⟨⟨⟨fun Z hz x hx => ?_,hf⟩,
        fun Z hz => apart_mono subset_union_right subset_rfl (ha Z hz)⟩,hy⟩
      exact mem_sdiff.2 ⟨hs Z hz hx,fun h => hy Z hz x h x hx (hr x)⟩
    · rintro ⟨⟨⟨hs,hf⟩,ha⟩,hy⟩
      refine ⟨⟨fun Z hz => (hs Z hz).trans sdiff_subset,hf⟩,fun Z hz x hx => ?_⟩
      rcases mem_union.mp hx with h|h
      · exact hy Z hz x h
      · exact ha Z hz x h
  · have h : Λ \ (Y ∪ X ∪ U A) = (Λ \ Y) \ (X ∪ U A) := by
      ext x; simp only [mem_sdiff,mem_union]; tauto
    rw [h]

theorem gOut_gas (hr : ∀ i, T i i) (Λ Y : Finset ι) (v : ι → R) (K : Finset ι → R) :
    gOut T Λ v K Y = gasOn T (Λ \ Y) v (outside T Y K) := by
  have h := gOut_union hr Λ Y ∅ v K
  rw [union_empty] at h
  refine h.trans ?_
  rw [gOut,filter_true_of_mem (fun A _ Z _ x hx => (notMem_empty x hx).elim),gasOn]
  simp only [empty_union]

theorem unitA_outside (hB : Apart T Y B) (hX : X ⊆ Λ \ Y) (v : ι → R) (K : Finset ι → R) :
    unitA T (Λ \ Y) v (outside T Y K) B X =
      if Apart T Y X then unitA T Λ v K B X else 0 := by
  have hs : ((fat T (Λ \ Y) B).filter fun A => B ∪ U A = X) =
      ((fat T Λ B).filter fun A => B ∪ U A = X) := by
    ext A
    simp only [fat,mem_filter,mem_fams]
    refine ⟨fun ⟨⟨⟨h,hf⟩,ha⟩,he⟩ =>
      ⟨⟨⟨fun Z hz => (h Z hz).trans sdiff_subset,hf⟩,ha⟩,he⟩,?_⟩
    rintro ⟨⟨⟨_,hf⟩,ha⟩,he⟩
    exact ⟨⟨⟨fun Z hz x hx => hX (he ▸ mem_union_right _ (mem_U.mpr ⟨Z,hz,hx⟩)),hf⟩,ha⟩,he⟩
  rw [unitA,hs]
  split_ifs with hap
  · refine sum_congr rfl fun A hA => ?_
    have he := (mem_filter.mp hA).2
    rw [off_prod,if_pos]
    intro Z hz y hy x hx
    exact hap y hy x (he ▸ mem_union_right _ (mem_U.mpr ⟨Z,hz,hx⟩))
  · refine sum_eq_zero fun A hA => ?_
    rw [off_prod,if_neg,mul_zero]
    intro h
    apply hap
    rw [← (mem_filter.mp hA).2]
    intro y hy x hx
    rcases mem_union.mp hx with h₁|h₁
    · exact hB y hy x h₁
    · obtain ⟨Z,hz,hx⟩ := mem_U.mp h₁
      exact h Z hz y hy x hx

/-- 在有洞 Y 的区域归并与 B 接触的聚合物。 -/
theorem unit_hole (hr : ∀ i, T i i) (hs : ∀ x y, T x y → T y x) (hB : B ⊆ Λ)
    (hap : Apart T Y B) (v : ι → R) (K : Finset ι → R) :
    gOut T Λ v K Y = ∑ X ∈ Λ.powerset.filter (Apart T Y),
      unitA T Λ v K B X * gOut T Λ v K (Y ∪ X) := by
  have hBY : B ⊆ Λ \ Y := fun x hx => mem_sdiff.mpr ⟨hB hx,fun hy => hap x hy x hx (hr x)⟩
  have he : Λ.powerset.filter (Apart T Y) = (Λ \ Y).powerset.filter (Apart T Y) := by
    ext X
    simp only [mem_filter,mem_powerset]
    exact ⟨fun ⟨ha,h⟩ => ⟨fun x hx => mem_sdiff.mpr ⟨ha hx,fun hy => h x hy x hx (hr x)⟩,h⟩,
      fun ⟨ha,h⟩ => ⟨ha.trans sdiff_subset,h⟩⟩
  rw [gOut_gas hr,gas_unit hr hs hBY,he,sum_filter]
  refine sum_congr rfl fun X hx => ?_
  rw [unitA_outside hap (mem_powerset.mp hx),gOut_union hr,ite_mul,zero_mul]

def insertOne (T : ι → ι → Prop) (Λ : Finset ι) (v : ι → R) (K k : Finset ι → R) :=
  ∑ Y ∈ Λ.powerset, k Y * gOut T Λ v K Y

def insertTwo (T : ι → ι → Prop) (Λ : Finset ι) (v : ι → R) (K k₁ k₂ : Finset ι → R) :=
  ∑ Y ∈ Λ.powerset, k₂ Y * ∑ X ∈ Λ.powerset.filter (Apart T Y), k₁ X * gOut T Λ v K (Y ∪ X)

/-- 引理 9.5(b) 的第一条等式。 -/
theorem lemma_9_5_b (hr : ∀ i, T i i) (hs : ∀ x y, T x y → T y x) (hB : B ⊆ Λ)
    (v : ι → R) (K k : Finset ι → R) :
    insertTwo T Λ v K (unitA T Λ v K B) k =
      insertOne T Λ v K k - insertOne T Λ v K (fun Y => if Apart T Y B then 0 else k Y) := by
  rw [insertTwo,insertOne,insertOne,← sum_sub_distrib]
  refine sum_congr rfl fun Y _ => ?_
  split_ifs with ha
  · rw [← unit_hole hr hs hB ha,zero_mul,sub_zero]
  · rw [sub_self]
    refine mul_eq_zero_of_right _ (sum_eq_zero fun X hx => mul_eq_zero_of_left ?_ _)
    refine sum_eq_zero fun A hA => ?_
    have hsub : B ⊆ X := (mem_filter.mp hA).2 ▸ subset_union_left
    exact (ha (apart_mono subset_rfl hsub (mem_filter.mp hx).2)).elim

end
end ConformalPhi4.Ins
