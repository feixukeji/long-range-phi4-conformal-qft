import ConformalPhi4.WardReducedJoin

/-! The two bounds for collecting a single insertion. -/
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
variable {r p c : ℝ} {q : Option ℝ} (hr : 0 ≤ r) (he : r = h ∨ r = t)
  (hq : ∀ a, q = some a → 0 ≤ a)
  (hf : globalCost L 0 0 r q (fun X => K X) ≠ ⊤)
  (hu : globalCost L 0 0 r q (fun X => k X) ≠ ⊤)

variable (hβ : 0 < β) (hβ' : β ≤ 1)
    (hn : globalCost L 0 0 r q (fun X => K X) ≤ ENNReal.ofReal β)

include H ho hs hk hb hx hr he hq hu hβ hβ' hn in
theorem join_bounds (hx₀ : x.lev = 0) :
    let z := ENNReal.ofReal (unitPrice ((L:ℝ)^5) 1 B.card) *
      globalCost L 0 0 r q (fun X => k X)
    globalCost L 0 0 r q (join L v K k B) ≤ z ∧
    globalCost L 0 0 r q (join L v K k B - bare L v k B) ≤ ENNReal.ofReal β * z := by
  intro z
  refine ⟨?_,join_error H ho hs hk hb hx hr he hq hu hβ hβ' hn hx₀⟩
  have hp : 1 ≤ base L 0 := by
    rw [base,Real.rpow_zero,one_mul]; exact one_le_pow₀ (by exact_mod_cast ho.pos)
  have hi := restricted_cost H ho hs hk hb hx hr he hq hu hx₀ hp le_rfl zero_le_one
    (hn.trans (ENNReal.ofReal_le_ofReal hβ'))
  rw [base,Real.rpow_zero,one_mul] at hi
  refine hi.trans (mul_le_mul_of_nonneg_left (polymerNorm_mono_poly ?_) zero_le)
  intro Y _
  dsimp only [restricted]
  split
  · exact zero_le
  exact le_rfl

include H hk hb hx in
lemma bare_support :
    SupportedOnPolymers L 0 (bare L v k B) ∧
    (∀ Y, ¬ B ⊆ Y → ∀ φ, bare L v k B Y φ = 0) ∧ ∀ Y, Regular (bare L v k B Y) := by
  exact ⟨support (fun _ _ _ => rfl) hk hb,
    fun Y hn => covers hx (fun h => hn (subset_union_left.trans h)),
    regular H hx _ _⟩

end
end ConformalPhi4.BMS.Fill
