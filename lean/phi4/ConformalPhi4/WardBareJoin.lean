import ConformalPhi4.WardReducedJoin

/-! What remains at contact after all background polymers are dropped. -/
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

lemma bare_fill (L : ℕ) (w : Blk → ℂ) (B X Y : Finset Blk) :
    fill (Tch L) B w (fun _ => 0) Y X =
      if X \ Y = B \ Y then ∏ i ∈ B \ Y, w i else 0 := by
  rw [fill,unitA_split,add_eq_left]
  refine sum_eq_zero fun C hC => ?_
  obtain ⟨Z,hZ⟩ := (mem_filter.mp hC).2.2
  rw [prod_eq_zero hZ (by simp [outside]),mul_zero]

include ho in
theorem bare_single (hx : x ∈ B) (hoff : ∀ Z, Z ≠ {x} → (k Z).toFun = fun _ => 0)
    (φ : Field σ hσ X) :
    bare L v k B X φ =
      if X = B then readSub k {x} φ * ∏ i ∈ B \ {x}, cell v φ i else 0 := by
  have he : (fun W => readSub (fun _ => Activity.const 0) W φ) = fun _ => 0 := by
    funext W
    simp only [readSub]
    split <;> rfl
  have ha : ¬ Apart (Tch L) {x} B := fun h =>
    h x (mem_singleton_self _) x hx (tch_refl ho.pos _)
  have hz (Z : Finset Blk) (hn : Z ≠ {x}) : readSub k Z φ = 0 := by
    simp only [readSub,hoff Z hn]
    split <;> rfl
  rw [bare,join,joinAt,he,sum_eq_single {x}]
  · rw [if_neg ha,bare_fill]
    split_ifs with h h'
    · rfl
    · by_cases hX : x ∈ X
      · exact False.elim (h' (by
          rw [← union_sdiff_of_subset (singleton_subset_iff.mpr hX),h,
            union_sdiff_of_subset (singleton_subset_iff.mpr hx)]))
      simp [readSub,hX]
    · exact False.elim (h (by rw [‹X = B›]))
    · rw [mul_zero]
  · intro Z _ hn
    simp [hz Z hn]
  intro hn
  rw [readSub,dif_neg (mt mem_powerset.mpr hn),ite_self,zero_mul]

end
end ConformalPhi4.BMS.Fill
