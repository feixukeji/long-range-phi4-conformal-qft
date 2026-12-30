import ConformalPhi4.WardFillIdentity

/-! A field-valued representative for the contact restriction. It
collects background polymers in the complement of the fixed hole. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.BMS.Fill
noncomputable section
open Flow Flow.FC Tiling Extraction Reblock Step Polymer Cluster Ins Classical
set_option maxHeartbeats 1100000
open BMS.Unit
variable {L σ : ℕ} {hσ : 2 ≤ σ} {B X Y Λ : Finset Blk} {h t κ β : ℝ}
  {K k : ∀ X, Activity σ hσ X} {v : ∀ l : Blk, Field σ hσ {l} → ℂ}
  (H : Good B h t v) (ho : Odd L)
  (hs : SupportedOnPolymers L 0 (fun X => K X))
  (hk : SupportedOnPolymers L 0 (fun X => k X))
  (hb : IsPoly L 0 B) {x : Blk} (hx : ∀ X, x ∉ X → ∀ φ, k X φ = 0)

def join (L : ℕ) (v : ∀ l : Blk, Field σ hσ {l} → ℂ)
    (K k : ∀ X, Activity σ hσ X) (B : Finset Blk) : RemainderData σ hσ :=
  fun X φ => joinAt (Tch L) B (cell v φ) (fun Y => readSub K Y φ) (fun Y => readSub k Y φ) X

lemma eval_join (φ : Field σ hσ Λ) (hy : X ⊆ Λ) :
    BMS.Unit.eval (join L v K k B) φ X =
      joinAt (Tch L) B (cell v φ) (fun Y => readSub K Y φ) (fun Y => readSub k Y φ) X := by
  rw [BMS.Unit.eval,dif_pos hy,join]
  exact join_congr (fun _ h => eval_cell φ hy h) (fun _ h => eval_sub φ hy h)
    (fun _ h => eval_sub φ hy h) _

include ho in
theorem update (K k : ∀ X, Activity σ hσ X) (v : ∀ l : Blk, Field σ hσ {l} → ℂ)
    (hb : B ⊆ Λ) (φ : Field σ hσ Λ) :
    let s := cell v φ
    let a := fun X => readSub K X φ
    let w := fun X => readSub k X φ
    insertOne (Tch L) Λ s a w =
      insertTwo (Tch L) Λ s a (BMS.Unit.eval (BMS.Unit.mark L v K B) φ) w +
        insertOne (Tch L) Λ s a (BMS.Unit.eval (join L v K k B) φ) := by
  intro s a w
  rw [contact_split (tch_refl ho.pos) (fun _ _ => tch_symm) hb s a w]
  refine congrArg₂ (· + ·) (sum_congr rfl fun Y _ => congrArg (_ * ·) (sum_congr rfl fun X hX => ?_))
    (sum_congr rfl fun X hX => ?_)
  · rw [eval_mark φ (mem_powerset.mp (mem_filter.mp hX).1)]
  · rw [eval_join φ (mem_powerset.mp hX)]

lemma read_poly (hs : SupportedOnPolymers L 0 (fun X => K X)) {φ : Field σ hσ X}
    (h : readSub K Y φ ≠ 0) : IsPoly L 0 Y := by
  by_contra hn
  apply h; unfold readSub; split; exact hs Y hn _; rfl

include hs hk hb in
theorem support : SupportedOnPolymers L 0 (join L v K k B) := by
  intro X hX φ
  by_contra hn
  refine hX ⟨join_conn (fun _ _ => tch_symm) hb.1 (fun _ h => (read_poly hs h).1)
    (fun _ h => (read_poly hk h).1) hn,?_⟩
  obtain ⟨Y,hY,hy⟩ := exists_ne_zero_of_sum_ne_zero hn
  have h1 : readSub k Y φ ≠ 0 := by
    by_contra hz; exact left_ne_zero_of_mul hy (by simp [hz])
  have h2 : fill (Tch L) B (cell v φ) (fun W => readSub K W φ) Y X ≠ 0 := right_ne_zero_of_mul hy
  obtain ⟨C,hC,hne⟩ := exists_ne_zero_of_sum_ne_zero h2
  intro z hz
  by_cases h : z ∈ Y
  · exact (read_poly hk h1).2 _ h
  have hz' : z ∈ B \ Y ∪ U C := by rw [(mem_filter.mp hC).2]; exact Finset.mem_sdiff.mpr ⟨hz,h⟩
  rcases mem_union.mp hz' with hm|hm
  · exact hb.2 z (Finset.mem_sdiff.mp hm).1
  obtain ⟨W,hw,hzW⟩ := mem_U.mp hm
  have hw' : readSub K W φ ≠ 0 := fun h₀ =>
    right_ne_zero_of_mul hne (prod_eq_zero hw (by simp [outside,h₀]))
  exact (read_poly hs hw').2 z hzW

include hx in
theorem covers (hn : ¬ B ∪ {x} ⊆ X) (φ : Field σ hσ X) : join L v K k B X φ = 0 := by
  by_contra h
  have hb := join_contains h
  apply hn
  refine union_subset hb (singleton_subset_iff.mpr ?_)
  obtain ⟨Y,hY,hy⟩ := exists_ne_zero_of_sum_ne_zero h
  apply mem_powerset.mp hY
  by_contra h₀
  apply left_ne_zero_of_mul hy
  simp only [readSub,dif_pos (mem_powerset.mp hY),hx Y h₀,ite_self]

end
end ConformalPhi4.BMS.Fill
