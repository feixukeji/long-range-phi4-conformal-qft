import ConformalPhi4.WardBulkKernelBound

/-! Global control of a bulk variation supported on point and pair
polymers. The finite combinatorial price is independent of the root. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.BMS
noncomputable section
open Tiling Classical ConformalPhi4.Lattice
set_option maxHeartbeats 1100000
variable {L : ℕ}

lemma pair_region (hl : 0 < L) (x : Blk) {X : Finset Blk}
    (hX : IsPoly L 0 X) (hx : x ∈ X) (hc : X.card ≤ 2) :
    X ⊆ (box x.pos 4).image (Blk.mk 0) := by
  intro y hy
  have he : y = ⟨0,y.pos⟩ := Blk.ext (hX.2 _ hy) rfl
  refine mem_image.mpr ⟨y.pos,mem_box.mpr fun i => ?_,he.symm⟩
  have h := polymer_diameter hl hX hy hx i
  have h₁ := h.trans (show 2*(X.card:ℝ) ≤ 4 by exact_mod_cast (show 2*X.card ≤ 4 by omega))
  exact_mod_cast h₁

theorem pairs_cost (hl : 0 < L) {a : Finset Blk → ℝ≥0∞} {b : ℝ≥0∞}
    (h : ∀ X, IsPoly L 0 X → X.card ≤ 2 → polymerWeight L 0 X * a X ≤ b)
    (hz : ∀ X, 2 < X.card → a X = 0) :
    polymerNorm L 0 0 a ≤ (2:ℝ≥0∞)^(9^3:ℕ) * b := by
  refine iSup_le fun x => ?_
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  let T := S.filter fun Y => Y.val.card ≤ 2
  have hc : T.image Subtype.val ⊆ ((box x.val.pos 4).image (Blk.mk 0)).powerset := by
    intro Y hy
    obtain ⟨Z,hz,rfl⟩ := mem_image.mp hy
    exact mem_powerset.mpr (pair_region hl x.val Z.property.1 Z.property.2 (mem_filter.mp hz).2)
  have ht : T.card ≤ 2^(9^3:ℕ) := by
    have h₁ := card_le_card hc
    rw [card_image_of_injective _ Subtype.val_injective,card_powerset] at h₁
    exact h₁.trans (Nat.pow_le_pow_right (by decide) (card_image_le.trans (by rw [card_box])))
  rw [← sum_filter_of_ne (p := fun Y => Y.val.card ≤ 2) (by
    intro Y _ hn; by_contra he; exact hn (by rw [hz _ (lt_of_not_ge he),mul_zero]))]
  refine (sum_le_sum fun Y hy => h _ Y.property.1 (mem_filter.mp hy).2).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) zero_le

end
end ConformalPhi4.BMS
