import ConformalPhi4.WardUnitActivity

/-! Collapse to one block. The new weight on that block may already contain
a polynomial. Every ordinary polymer in the correction avoids that closed block. -/
open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Unit
noncomputable section
open Flow Flow.FC Tiling Step Cluster Polymer Extraction ActBound Ins Classical
set_option maxHeartbeats 800000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {B X Y Λ : Finset Blk} {h t κ β : ℝ}
  {K : ∀ X, Activity σ hσ X} {v : ∀ l : Blk, Field σ hσ {l} → ℂ}
variable {b : Blk}

def avoid (L : ℕ) (b : Blk) (K : ∀ Y, Activity σ hσ Y) (Y) : Activity σ hσ Y :=
  if Apart (Tch L) {b} Y then K Y else Activity.const 0

lemma avoid_zero (hn : ¬ Apart (Tch L) {b} Y) (φ : Field σ hσ X) :
    readSub (avoid L b K) Y φ = 0 := by
  simp only [readSub,avoid,if_neg hn]; split <;> rfl

lemma avoid_sub (ha : Apart (Tch L) {b} Y) (φ : Field σ hσ X) :
    readSub (avoid L b K) Y φ = readSub K Y φ := by
  simp only [readSub,avoid,if_pos ha]

lemma avoid_support (b : Blk) (hs : SupportedOnPolymers L 0 (fun X => K X)) :
    SupportedOnPolymers L 0 (fun X => avoid L b K X) := by
  intro Y hy φ
  dsimp only [avoid]
  split
  · exact hs Y hy φ
  · rfl

lemma avoid_cost (b : Blk) (r : ℝ) (q : Option ℝ) :
    globalCost L 0 0 r q (fun X => avoid L b K X) ≤ globalCost L 0 0 r q (fun X => K X) := by
  refine polymerNorm_mono_poly fun X _ => ?_
  dsimp only [avoid]
  split
  · exact le_rfl
  · have he : (Activity.const (σ := σ) (hσ := hσ) (X := X) 0).toFun = fun _ => 0 := rfl
    cases q <;> simp [he,localCost,fieldNorm,zeroFieldNorm]

lemma avoid_single (v : ∀ l : Blk, Field σ hσ {l} → ℂ) :
    mark L v (avoid L b K) {b} = pureWeight v {b} := by
  funext X φ
  rw [mark,Pi.add_apply,Pi.add_apply,add_eq_left,correction]
  refine sum_eq_zero fun 𝒜 ha => ?_
  obtain ⟨hf,_,Y,hY⟩ := info ha
  rw [prod_eq_zero hY (avoid_zero (hf Y hY).2 φ),zero_mul]

lemma eval_pure (φ : Field σ hσ Λ) (hx : X ⊆ Λ) :
    eval (pureWeight v B) φ X = if X = B then ∏ l ∈ B, cell v φ l else 0 := by
  rw [eval,dif_pos hx,pureWeight]
  split_ifs with he
  · subst X
    exact prod_congr rfl fun _ hl => eval_cell φ hx hl
  · rfl

lemma insert_pure (v₀ : Blk → ℂ) (k : Finset Blk → ℂ)
    (hb : B ⊆ Λ) (φ : Field σ hσ Λ) :
    insertOne (Tch L) Λ v₀ k (eval (pureWeight v B) φ) =
      (∏ l ∈ B, cell v φ l) * gOut (Tch L) Λ v₀ k B := by
  rw [insertOne,sum_eq_single_of_mem B (mem_powerset.mpr hb)]
  · rw [eval_pure φ hb,if_pos rfl]
  · intro X hx hn
    rw [eval_pure φ (mem_powerset.mp hx),if_neg hn,zero_mul]

/-- The background change is invisible on any complement with b in the hole. -/
lemma avoid_hole {v' : ∀ l : Blk, Field σ hσ {l} → ℂ} (hb : b ∈ X)
    (he : ∀ l, l ≠ b → v' l = v l) (φ : Field σ hσ Λ) :
    gOut (Tch L) Λ (cell v' φ) (fun Y => readSub (avoid L b K) Y φ) X =
      gOut (Tch L) Λ (cell v φ) (fun Y => readSub K Y φ) X := by
  refine sum_congr rfl fun 𝒜 ha => ?_
  refine congrArg₂ (· * ·) (prod_congr rfl fun l hl => ?_) (prod_congr rfl fun Y hy => ?_)
  · have hn : l ≠ b := fun h => (mem_sdiff.mp hl).2 (mem_union_left _ (h.symm ▸ hb))
    simp only [cell,he l hn]
  · exact avoid_sub (apart_mono (singleton_subset_iff.mpr hb) subset_rfl
      ((mem_filter.mp ha).2 Y hy)) φ

theorem collapse (ho : Odd L) (hb : b ∈ B) (hB : B ⊆ Λ)
    {v' : ∀ l : Blk, Field σ hσ {l} → ℂ} (he : ∀ l, l ≠ b → v' l = v l)
    (K : ∀ X, Activity σ hσ X) (φ : Field σ hσ Λ) :
    let I := insertOne (Tch L) Λ (cell v φ) (fun Y => readSub K Y φ)
    I (eval (pureWeight v' B) φ) = I (eval (pureWeight v' {b}) φ) -
      I (eval (correction L v' (avoid L b K) B) φ) := by
  intro I
  let J := insertOne (Tch L) Λ (cell v' φ) (fun Y => readSub (avoid L b K) Y φ)
  have hJ : J (eval (mark L v' (avoid L b K) B) φ) =
      J (eval (pureWeight v' {b}) φ) := by
    rw [← avoid_single (L := L) (K := K) v']
    exact (insert_mark ho hB φ).trans
      (insert_mark ho (singleton_subset_iff.mpr (hB hb)) φ).symm
  have hI : I (eval (pureWeight v' {b}) φ) = J (eval (pureWeight v' {b}) φ) := by
    unfold I J
    rw [insert_pure _ _ (singleton_subset_iff.mpr (hB hb)),
      insert_pure _ _ (singleton_subset_iff.mpr (hB hb)),
      avoid_hole (mem_singleton_self _) he]
  rw [eq_sub_iff_add_eq,hI,← hJ]
  unfold I J insertOne
  rw [← sum_add_distrib]
  refine sum_congr rfl fun X hx => ?_
  have hs := mem_powerset.mp hx
  rw [eval,dif_pos hs,eval,dif_pos hs,eval,dif_pos hs,mark,Pi.add_apply,Pi.add_apply,← add_mul]
  by_cases h : b ∈ X
  · rw [avoid_hole h he]
  · have hn : ¬ B ⊆ X := fun hu => h (hu hb)
    rw [correction_off hn,pureWeight,if_neg (fun he : X = B => h (he.symm ▸ hb))]
    simp

end
end ConformalPhi4.BMS.Unit
