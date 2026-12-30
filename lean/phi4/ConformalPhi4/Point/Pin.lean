import ConformalPhi4.Point.Valuation

/-! 固定其余根，插入一个任意活动度。收集一次场时
保留含指定根的子集，余项的标记数严格减少。 -/
open Finset
namespace ConformalPhi4.Point.Labels
noncomputable section
open BMS Polymer Extraction Ins Volume Classical
set_option maxHeartbeats 1600000
variable {τ ι : Type} [DecidableEq ι]
  {T : τ → τ → Prop} {x : τ} {B Λ : Finset τ}
  {s : Finset ι} {i : ι}
  {v : τ → ℂ} {K : Finset τ → ℂ} {w u : ι → Finset τ → ℂ}
  {p : Finset τ → ℂ}

lemma around_congr (he : ∀ j ∈ s, w j = u j) :
    around T Λ v K w s p = around T Λ v K u s p := by
  refine coeff_congr fun t ht => ?_
  rw [corners,corners,sum_congr rfl (fun j hj => he j (ht hj))]

lemma around_sum {α : Type} (t : Finset α) (f : α → Finset τ → ℂ) (c : α → ℂ) :
    around T Λ v K w s (∑ j ∈ t, c j • f j) =
      ∑ j ∈ t, c j * around T Λ v K w s (f j) := by
  have h (k : Finset τ → ℂ) :
      insertOne T Λ v k (∑ j ∈ t, c j • f j) =
        ∑ j ∈ t, c j * insertOne T Λ v k (f j) := by
    simp only [insertOne,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  simp only [around,Labels.mixed,Point.Labels.coeff,h,zsmul_eq_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

variable (hr : ∀ i, T i i) (hs : ∀ i j, T i j → T j i)
include hr hs

lemma mixed_around (hi : i ∉ s) (hx : At x (w i)) :
    Labels.mixed (gasOn T Λ v) K w (insert i s) = around T Λ v K w s (w i) := by
  rw [mixed_insert _ _ _ hi]
  exact coeff_congr fun _ _ => by rw [gas_add hr hs _ _ _ hx,add_sub_cancel_left]

lemma around_touch (hi : i ∈ s) (hx : At x (w i)) (hp : At x p) :
    around T Λ v K w s p = 0 := by
  refine missing _ hi fun t _ ht => ?_
  have he : corners K w (insert i t) = corners K w t + w i := by
    rw [corners,sum_insert ht,corners,add_comm (w i),add_assoc]
  dsimp only
  rw [he,insert_add hr hs _ _ _ _ hx,pair_touch _ _ _ hx hp (hr _),add_zero]

theorem collect_root (hi : i ∉ s) (hx : At x (w i)) (hb : x ∈ B) (hB : B ⊆ Λ)
    (hw : ∀ j ∈ s, ∃ y, At y (w j)) :
    Labels.mixed (gasOn T Λ v) K w (insert i s) =
      ∑ t ∈ s.powerset, around T Λ v K w (s \ t) (unitPart T B v K w (insert i t)) := by
  have hw' : ∀ j ∈ insert i s, ∃ y, At y (w j) := by
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact ⟨_,hx⟩
    exact hw j hj
  rw [unit_expansion hr hs hB hw',split_sum _ hi]
  have hz (t) (ht : t ∈ s.powerset) :
      around T Λ v K w (insert i s \ t) (unitPart T B v K w t) = 0 :=
    around_touch hr hs (mem_sdiff.mpr ⟨mem_insert_self ..,fun h => hi (mem_powerset.mp ht h)⟩)
      hx (part_anchor _ _ _ _ _ hb)
  simp only [sum_eq_zero hz,zero_add]
  refine sum_congr rfl fun t _ => ?_
  rw [show insert i s \ insert i t = s \ t from by
    ext j
    by_cases hj : j = i <;> simp [hj,hi]]

end
end ConformalPhi4.Point.Labels
