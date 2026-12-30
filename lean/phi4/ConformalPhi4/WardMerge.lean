import ConformalPhi4.WardTwo

/-! 在有洞区域归并活动度，得到 (9.1) 和引理 9.5(b) 的合并项。 -/
open Finset
namespace ConformalPhi4.Ins
open Polymer Extraction Classical
noncomputable section

variable {ι R : Type*} [CommRing R] {T : ι → ι → Prop} {Λ X Y B : Finset ι}

/-- 对任意洞 Y，插入位于 B 去掉 Y 的部分，屏蔽接触 Y 的体聚合物。 -/
theorem merge_hole (hr : ∀ i, T i i) (hs : ∀ x y, T x y → T y x)
    (hB : B ⊆ Λ) (v : ι → R) (K : Finset ι → R) (Y : Finset ι) :
    gOut T Λ v K Y = ∑ Z ∈ (Λ \ Y).powerset,
      unitA T (Λ \ Y) v (outside T Y K) (B \ Y) Z * gOut T Λ v K (Y ∪ Z) := by
  have h : B \ Y ⊆ Λ \ Y := sdiff_subset_sdiff hB subset_rfl
  rw [gOut_gas hr,gas_unit hr hs h]
  exact sum_congr rfl fun Z _ => by rw [gOut_union hr]

/-- 将支集 Y 扩大到至少覆盖 B。 -/
def mergeAt (T : ι → ι → Prop) (Λ B : Finset ι) (v : ι → R)
    (K k : Finset ι → R) (X : Finset ι) : R :=
  ∑ Y ∈ Λ.powerset, k Y * ∑ Z ∈ (Λ \ Y).powerset.filter (fun Z => Y ∪ Z = X),
    unitA T (Λ \ Y) v (outside T Y K) (B \ Y) Z

theorem mergeAt_support {v : ι → R} {K k : Finset ι → R}
    (hne : mergeAt T Λ B v K k X ≠ 0) :
    B ⊆ X ∧ X ⊆ Λ ∧ ∃ Y ⊆ X, k Y ≠ 0 := by
  obtain ⟨Y,hy,hm⟩ := exists_ne_zero_of_sum_ne_zero hne
  have hk := left_ne_zero_of_mul hm
  have hu := right_ne_zero_of_mul hm
  obtain ⟨Z,hz,hu⟩ := exists_ne_zero_of_sum_ne_zero hu
  obtain ⟨A,hA,_⟩ := exists_ne_zero_of_sum_ne_zero hu
  have hsub : B \ Y ⊆ Z := (mem_filter.mp hA).2 ▸ subset_union_left
  obtain ⟨hz',hx⟩ := mem_filter.mp hz
  subst X
  refine ⟨fun x hx => ?_,union_subset (mem_powerset.mp hy)
    ((mem_powerset.mp hz').trans sdiff_subset), Y, subset_union_left,hk⟩
  by_cases h : x ∈ Y
  · exact mem_union_left _ h
  · exact mem_union_right _ (hsub (mem_sdiff.mpr ⟨hx,h⟩))

theorem mergeAt_eq (hr : ∀ i, T i i) (hs : ∀ x y, T x y → T y x)
    (hB : B ⊆ Λ) (v : ι → R) (K k : Finset ι → R) :
    insertOne T Λ v K (mergeAt T Λ B v K k) = insertOne T Λ v K k := by
  unfold insertOne mergeAt
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun Y hY => ?_
  rw [merge_hole hr hs hB v K Y,mul_sum]
  rw [← sum_fiberwise_of_maps_to (s := (Λ \ Y).powerset) (t := Λ.powerset)
    (g := fun Z => Y ∪ Z) (fun Z hZ => mem_powerset.mpr
      (union_subset (mem_powerset.mp hY) ((mem_powerset.mp hZ).trans sdiff_subset)))]
  refine sum_congr rfl fun X _ => ?_
  rw [mul_sum,sum_mul]
  exact sum_congr rfl fun Z hz => by rw [(mem_filter.mp hz).2,mul_assoc]

/-- 引理 9.5(b)，接触修正写为支在两锚集合并集上的单插入。 -/
theorem two_merge (hr : ∀ i, T i i) (hs : ∀ x y, T x y → T y x)
    (hB : B ⊆ Λ) {C : Finset ι} (v : ι → R) (K k : Finset ι → R)
    (hc : ∀ Y, k Y ≠ 0 → C ⊆ Y) :
    ∃ r : Finset ι → R, (∀ X, r X ≠ 0 → B ∪ C ⊆ X) ∧
      insertTwo T Λ v K (unitA T Λ v K B) k = insertOne T Λ v K k - insertOne T Λ v K r := by
  let a := fun Y => if Apart T Y B then (0:R) else k Y
  refine ⟨mergeAt T Λ B v K a, fun X hx => ?_, ?_⟩
  · obtain ⟨hb,_,Y,hY,hk⟩ := mergeAt_support hx
    have hne : k Y ≠ 0 := fun h => hk (by simp [a,h])
    exact union_subset hb ((hc Y hne).trans hY)
  · rw [mergeAt_eq hr hs hB]
    exact lemma_9_5_b hr hs hB v K k

/-- 非空团的精确修正项，保留 Y 上的多项式及块权。 -/
def mergeCorrection (T : ι → ι → Prop) (Λ Y B : Finset ι) (v : ι → R)
    (K : Finset ι → R) (Z : Finset ι) : R :=
  ∑ A ∈ (fat T (Λ \ Y) (B \ Y)).filter (fun A => (B \ Y) ∪ U A = Z ∧ A.Nonempty),
    (∏ i ∈ (B \ Y) \ U A, v i) * ∏ W ∈ A, outside T Y K W

/-- 文稿 (9.1)。Y 可以是 B 的任意子集。 -/
theorem formula_9_1 (hr : ∀ i, T i i) (hs : ∀ x y, T x y → T y x)
    (hB : B ⊆ Λ) (hY : Y ⊆ B) (v : ι → R) (K : Finset ι → R) (p : R) :
    p * wt v B * gOut T Λ v K B =
      p * wt v Y * gOut T Λ v K Y -
      p * wt v Y * ∑ Z ∈ (Λ \ Y).powerset,
        mergeCorrection T Λ Y B v K Z * gOut T Λ v K (Y ∪ Z) := by
  have hz : B \ Y ∈ (Λ \ Y).powerset := mem_powerset.mpr (sdiff_subset_sdiff hB subset_rfl)
  have h : gOut T Λ v K Y = wt v (B \ Y) * gOut T Λ v K B +
      ∑ Z ∈ (Λ \ Y).powerset, mergeCorrection T Λ Y B v K Z * gOut T Λ v K (Y ∪ Z) := by
    rw [merge_hole hr hs hB v K Y]
    simp only [unitA_split,add_mul,sum_add_distrib,ite_mul,zero_mul,mergeCorrection]
    rw [sum_ite_eq' _ _ _,if_pos hz,union_sdiff_of_subset hY]
    rfl
  have hw : wt v (B \ Y) * wt v Y = wt v B := prod_sdiff hY
  rw [h,← hw]; ring

end
end ConformalPhi4.Ins
