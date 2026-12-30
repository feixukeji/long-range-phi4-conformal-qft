import ConformalPhi4.WardConstantChange

/-! Change of the whole product of cell weights on a small set.
Only the changed factor spends the field regulator. -/
open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Unit
noncomputable section
open Flow Flow.FC Tiling Projection Classical
set_option maxHeartbeats 1500000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {B X Y : Finset Blk} {h t κ r : ℝ}
  {v w : ∀ l : Blk, Field σ hσ {l} → ℂ} {b : ℝ≥0∞}
  (hv : Good B h t v) (hw : Good B h t w)
local notation "VX" => Field σ hσ X

lemma cell_jet (hv : Good B h t v) (hr : 0 ≤ r) (he : r = h ∨ r = t) {l : Blk}
    (hl : l ∈ B) (φ : VX) : JetBound r φ (fun ψ => cell v ψ l) 2 := by
  refine ⟨hv.cell_regular hl _,?_⟩
  by_cases hx : l ∈ X
  · simp only [cell,dif_pos hx]
    refine (fieldJet_restrict_le (hv _ hl).1 _ _ _).trans ?_
    rcases he with rfl|rfl
    · exact ((hv _ hl).2 _).1
    · exact ((hv _ hl).2 _).2
  · simp only [cell,dif_neg hx]
    exact (fieldJet_const_le φ r 1).trans (by norm_num)

include hv hw in
theorem cells_change (hr : 0 ≤ r) (he : r = h ∨ r = t) (φ : VX)
    (hd : ∀ l ∈ B, fieldJet r (fun ψ => cell v ψ l - cell w ψ l) φ ≤ b)
    (hy : Y ⊆ B) :
    JetBound r φ (fun ψ => (∏ l ∈ Y, cell v ψ l) - ∏ l ∈ Y, cell w ψ l)
      ((Y.card:ℝ≥0∞) * 2^Y.card * b) := by
  induction Y using Finset.induction_on with
  | empty =>
    simp only [prod_empty,sub_self,card_empty,Nat.cast_zero,zero_mul]
    exact ⟨Regular.const _,by simp⟩
  | @insert l Y hl ih =>
    obtain ⟨hl',hy'⟩ := insert_subset_iff.mp hy
    let H : Good Y h t w := fun l hx => hw l (hy' hx)
    have hs := (cell_jet hv hr he hl' φ).mul (ih hy') hr
    have ht : JetBound r φ (fun ψ => cell v ψ l - cell w ψ l) b :=
      ⟨(hv.cell_regular hl' X).sub (hw.cell_regular hl' X),hd l hl'⟩
    have hp : JetBound r φ (fun ψ => ∏ l ∈ Y, cell w ψ l) (2^Y.card) :=
      ⟨Regular.prod Y (fun _ h => H.cell_regular h X),H.product_jet hr he subset_rfl φ⟩
    have ha := hs.add (ht.mul hp hr)
    have heq : (fun ψ : VX => (∏ x ∈ insert l Y, cell v ψ x) - ∏ x ∈ insert l Y, cell w ψ x) =
        fun ψ => cell v ψ l * ((∏ x ∈ Y, cell v ψ x) - ∏ x ∈ Y, cell w ψ x) +
          (cell v ψ l - cell w ψ l) * ∏ x ∈ Y, cell w ψ x := by
      funext ψ
      rw [prod_insert hl,prod_insert hl]; ring
    rw [heq,card_insert_of_notMem hl,Nat.cast_succ,pow_succ]
    refine ⟨ha.1,ha.2.trans ?_⟩
    refine le_trans ?_ (le_of_eq (by ring :
      2 * ((Y.card:ℝ≥0∞)*2^Y.card*b) + 2 * (b*2^Y.card) = (Y.card+1:ℝ≥0∞)*(2^Y.card*2)*b))
    exact add_le_add le_rfl (le_mul_of_one_le_left zero_le (by norm_num))

include hv hw in
theorem product_gap {q : Option ℝ} (hr : 0 ≤ r) (he : r = h ∨ r = t)
    (hq : ∀ a, q = some a → 0 ≤ a)
    (hd : ∀ l ∈ B, localCost r q (fun ψ => v l ψ - w l ψ) ≤ b) :
    localCost r q (fun φ : Field σ hσ B => (∏ l ∈ B, cell v φ l) - ∏ l ∈ B, cell w φ l) ≤
      (B.card:ℝ≥0∞)*2^B.card*b := by
  have hf (l) (hl : l ∈ B) := (hv l hl).1.sub (hw l hl).1
  cases q with
  | none =>
    refine (cells_change hv hw hr he 0 (b := b) ?_ subset_rfl).2
    intro l hl
    simp only [cell,dif_pos hl]
    exact (fieldJet_restrict_le (hf l hl) (singleton_subset_iff.mpr hl) r 0).trans
      (by rw [map_zero]; exact hd l hl)
  | some a =>
    have ha := hq a rfl
    refine fieldNorm_le_of_jet fun φ => ?_
    rw [mul_assoc]
    refine (cells_change hv hw hr he φ (b := b * ENNReal.ofReal (largeReg a φ)) ?_ subset_rfl).2
    intro l hl
    simp only [cell,dif_pos hl]
    have hs := singleton_subset_iff.mpr hl
    have hg : largeReg a (restrictField hs φ) ≤ largeReg a φ := by
      rw [reg_restrict]
      exact (prod_le_prod_of_subset_of_one_le hs (fun x _ => zero_le_one.trans (regBlock_one ha φ x))
        (fun x _ _ => regBlock_one ha φ x)).trans_eq (reg_restrict a φ subset_rfl).symm
    exact (fieldJet_restrict_le (hf l hl) hs r φ).trans
      ((fieldJet_le_fieldNorm_mul _ _ _ _).trans
        (mul_le_mul (hd l hl) (ENNReal.ofReal_le_ofReal hg) zero_le zero_le))

end
end ConformalPhi4.BMS.Unit
