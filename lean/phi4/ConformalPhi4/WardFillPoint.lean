import ConformalPhi4.WardFillSymm

/-! On a region containing the marked block, the collapsed point
product plus its correction is exactly the collected mark. -/
open Finset
namespace ConformalPhi4.BMS.Fill
noncomputable section
open Cluster Polymer Extraction Ins Classical
set_option maxHeartbeats 1400000
variable {ι : Type} {T : ι → ι → Prop} {B X Y Λ : Finset ι} {y : ι}
  {v v' : ι → ℂ} {K w : Finset ι → ℂ}
  (hr : ∀ x, T x x) (hs : ∀ x y, T x y → T y x)
  (hy : y ∈ B) (hv : ∀ x, x ≠ y → v' x = v x)

include hv in
lemma fixed_hole (hx : y ∈ X) (Λ : Finset ι) (K : Finset ι → ℂ) :
    gOut T Λ v' (outside T {y} K) X = gOut T Λ v K X := by
  refine sum_congr rfl fun C hC => congrArg₂ (· * ·)
    (prod_congr rfl fun i hi => hv i ?_) (prod_congr rfl fun Y hY => ?_)
  · exact fun h => (mem_sdiff.mp hi).2 (mem_union_left _ (h.symm ▸ hx))
  exact if_pos (apart_mono (singleton_subset_iff.mpr hx) subset_rfl ((mem_filter.mp hC).2 Y hY))

include hr hs hy hv in
lemma fixed_insert (hb : B ⊆ Λ) (K : Finset ι → ℂ) :
    insertOne T Λ v K (fun X => unitA T X v' (outside T {y} K) B X) =
      gasOn T Λ v' (outside T {y} K) := by
  rw [gas_unit hr hs hb]
  refine sum_congr rfl fun X hX => ?_
  dsimp only
  rw [unit_local (mem_powerset.mp hX)]
  by_cases hx : y ∈ X
  · rw [fixed_hole hv hx]
  have hz : unitA T X v' (outside T {y} K) B X = 0 :=
    by_contra fun h => hx (unit_contains h hy)
  rw [hz,zero_mul,zero_mul]

lemma isolated (T : ι → ι → Prop) (v : ι → ℂ) (K : Finset ι → ℂ) (y : ι) :
    (fun X => unitA T X v (outside T {y} K) {y} X) =
      (fun X => if X = {y} then v y else 0) := by
  funext X
  rw [unitA_split,prod_singleton,add_eq_left]
  refine sum_eq_zero fun C hC => ?_
  obtain ⟨hf,_,h⟩ := mem_filter.mp hC
  obtain ⟨Z,hZ⟩ := h
  rw [prod_eq_zero hZ (show outside T {y} K Z = 0 from if_neg ((mem_filter.mp hf).2 Z hZ)),mul_zero]

include hr hs hy hv in
theorem collect_fixed (K : Finset ι → ℂ) (X : Finset ι) :
    joinAt T B v K (fun Y => if Y = {y} then v' y else 0) X =
      unitA T X v' (outside T {y} K) B X := by
  refine insertion_ext (v := v) (K := K) (g := fun X => unitA T X v' (outside T {y} K) B X) hr (fun Λ => ?_) X
  by_cases hb : B ⊆ Λ
  · let w := fun Y : Finset ι => if Y = {y} then v' y else 0
    have hh := contact_split hr hs hb v K w
    have hz : insertTwo T Λ v K (unitA T Λ v K B) w = 0 := by
      refine sum_eq_zero fun Y _ => ?_
      by_cases hY : Y = {y}
      · subst Y
        refine mul_eq_zero_of_right _ (sum_eq_zero fun U hU => mul_eq_zero_of_left ?_ _)
        by_contra hn
        exact (mem_filter.mp hU).2 y (mem_singleton_self _) y (unit_contains hn hy) (hr y)
      simp [w,hY]
    rw [hz,zero_add] at hh
    rw [← hh,fixed_insert hr hs hy hv hb]
    have h := fixed_insert hr hs (mem_singleton_self y) hv
      (singleton_subset_iff.mpr (hb hy)) K
    rw [isolated] at h
    exact h
  refine sum_congr rfl fun Z hZ => ?_
  have hn : ¬B ⊆ Z := fun h => hb (h.trans (mem_powerset.mp hZ))
  have h₁ : joinAt T B v K (fun Y => if Y = {y} then v' y else 0) Z = 0 :=
    by_contra fun h => hn (join_contains h)
  have h₂ : unitA T Z v' (outside T {y} K) B Z = 0 :=
    by_contra fun h => hn (unit_contains h)
  dsimp only
  rw [h₁,h₂]

end
end ConformalPhi4.BMS.Fill
