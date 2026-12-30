import ConformalPhi4.WardFillGlobal

/-! Multiplying an insertion by the unit in its complement costs a
constant per anchor block. This also holds at negative weight. -/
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

def expense (r : ℝ) (q : Option ℝ) (K : ∀ X, Activity σ hσ X) (X) :=
  localCost r q (K X)

def restricted (L : ℕ) (r : ℝ) (q : Option ℝ) (k : ∀ X, Activity σ hσ X) (B Y) :=
  if Apart (Tch L) Y B then 0 else expense r q k Y

include hs in
lemma expense_off (r : ℝ) (q : Option ℝ) (hn : ¬ IsPoly L 0 X) :
    expense r q K X = 0 := by
  have hz : (K X).toFun = fun _ => 0 := funext (hs X hn)
  cases q <;> simp [expense,localCost,hz,fieldNorm,zeroFieldNorm]

include ho hs hf in
lemma expense_finite (X) : expense r q K X ≠ ⊤ := by
  by_cases h : IsPoly L 0 X
  · exact ne_top_of_le_ne_top hf (le_polymerNorm ho.pos le_rfl h (expense r q K))
  exact (expense_off hs r q h).trans_ne ENNReal.zero_ne_top

include H ho hs hk hx hr he hq hf hu in
theorem local_cost (X : Finset Blk) :
    localCost r q (join L v K k B X) ≤ ENNReal.ofReal
      (joinCap L (fun W => (expense r q K W).toReal)
        (fun Y => (restricted L r q k B Y).toReal) x B X) := by
  have h₁ (Y) : ENNReal.ofReal (restricted L r q k B Y).toReal = restricted L r q k B Y := by
    apply ENNReal.ofReal_toReal
    unfold restricted; split; exact ENNReal.zero_ne_top; exact expense_finite ho hk hu Y
  have h₂ (W) : ENNReal.ofReal (expense r q K W).toReal = expense r q K W :=
    ENNReal.ofReal_toReal (expense_finite ho hs hf W)
  rw [funext (expansion (B := B) (K := K) (v := v) (L := L) hx (X := X))]
  have hreg (Y) (C) := item_regular H K k L X Y C
  refine (localCost_sum _ (fun Y _ => Regular.sum _ fun C _ => hreg Y C) r q).trans ?_
  unfold joinCap
  rw [ENNReal.ofReal_sum_of_nonneg (fun Y _ => mul_nonneg ENNReal.toReal_nonneg
    (unitCap_nonneg (fun _ => ENNReal.toReal_nonneg) _ _))]
  refine sum_le_sum fun Y hY => ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,h₁,unitCap,ENNReal.ofReal_sum_of_nonneg
    (fun C _ => mul_nonneg (by positivity) (prod_nonneg (fun _ _ => ENNReal.toReal_nonneg))),mul_sum]
  refine (localCost_sum _ (fun C _ => hreg Y C) r q).trans (sum_le_sum fun C hC => ?_)
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
  simp_rw [h₂]
  exact item_cost H ho hr he hq K k (mem_powerset.mp (mem_filter.mp hY).1) hC

include H ho hs hk hb hx hr he hq hf hu in
theorem cost (hx₀ : x.lev = 0) (hp : 1 ≤ base L p) (hβ : 0 ≤ β) (hc : 0 ≤ c)
    (hn : globalCost L 0 p r q (fun X => K X) ≤ ENNReal.ofReal β)
    (hd : polymerNorm L 0 p (restricted L r q k B) ≤ ENNReal.ofReal c) :
    globalCost L 0 p r q (join L v K k B) ≤ ENNReal.ofReal (c * unitPrice (base L p) β B.card) := by
  refine aggregate ho (u := expense r q K) hb.2 hx₀ hp hβ hc (fun X => expense_off hs r q)
    ?_ hn hd (fun X _ => local_cost H ho hs hk hx hr he hq hf hu X)
  intro Y hY
  simp [restricted,expense_off hk r q hY]

end
end ConformalPhi4.BMS.Fill
