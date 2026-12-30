import ConformalPhi4.WardReducedUnit

/-! The error made by dropping every ordinary polymer in a contact
insertion. Both field norms use the same estimate. -/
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

def bare (L : ℕ) (v : ∀ l : Blk, Field σ hσ {l} → ℂ)
    (k : ∀ X, Activity σ hσ X) (B : Finset Blk) :=
  join L v (fun _ => Activity.const 0) k B

include hx in
lemma difference (X : Finset Blk) :
    (join L v K k B - bare L v k B) X =
      fun φ => ∑ Y ∈ X.powerset.filter (fun Y => x ∈ Y),
        ∑ C ∈ families L (B \ Y) (X \ Y), item L v K k B X Y C φ := by
  funext φ
  rw [Pi.sub_apply,Pi.sub_apply,bare,expansion hx,expansion hx,← sum_sub_distrib]
  refine sum_congr rfl fun Y _ => ?_
  rw [← sum_sub_distrib,← sum_filter_of_ne (p := Finset.Nonempty) (by
    intro C hC hn
    by_contra h
    have he := not_nonempty_iff_eq_empty.mp h
    apply hn
    simp [he,item])]
  rw [idx,filter_filter]
  refine sum_congr rfl fun C hC => ?_
  obtain ⟨Z,hZ⟩ := (info hC).2.2
  rw [sub_eq_self,item]
  have he : outside (Tch L) Y
      (fun W => readSub (fun _ => Activity.const 0) W φ) Z = 0 := by
    simp only [outside,readSub]
    split_ifs <;> rfl
  rw [prod_eq_zero hZ he,mul_zero,mul_zero]

include H ho hs hk hx hr he hq hu hβ hβ' hn in
lemma difference_local (X : Finset Blk) :
    localCost r q ((join L v K k B - bare L v k B) X) ≤
      ENNReal.ofReal β * ENNReal.ofReal
        (joinCap L (fun Y => (reduced β r q K Y).toReal)
          (fun Y => (expense r q k Y).toReal) x B X) := by
  have hreg (Y) (C) := item_regular H K k L X Y C
  rw [difference hx,joinCap,ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
    mul_nonneg ENNReal.toReal_nonneg (unitCap_nonneg (fun _ => ENNReal.toReal_nonneg) _ _)),mul_sum]
  refine (localCost_sum _ (fun Y _ => Regular.sum _ fun C _ => hreg Y C) r q).trans
    (sum_le_sum fun Y hY => ?_)
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (expense_finite ho hk hu Y),
    mul_left_comm]
  refine (localCost_sum _ (fun C _ => hreg Y C) r q).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (divided_cap ho hs hβ hβ' hn (B \ Y) (X \ Y)) zero_le))
  rw [mul_sum]
  refine sum_le_sum fun C hC => ?_
  have hi : C ∈ idx L B X Y := mem_filter.mpr
    ⟨(mem_filter.mp hC).1,(mem_filter.mp hC).2.1⟩
  refine (item_cost H ho hr he hq K k (mem_powerset.mp (mem_filter.mp hY).1) hi).trans
    (mul_le_mul_of_nonneg_right ?_ zero_le)
  split
  · exact zero_le
  exact le_rfl

include H ho hs hk hb hx hr he hq hu hβ hβ' hn in
theorem join_error (hx₀ : x.lev = 0) :
    globalCost L 0 0 r q (join L v K k B - bare L v k B) ≤
      ENNReal.ofReal β * (ENNReal.ofReal (unitPrice ((L:ℝ)^5) 1 B.card) *
        globalCost L 0 0 r q (fun X => k X)) := by
  let d := globalCost L 0 0 r q (fun X => k X)
  have hp : 1 ≤ base L 0 := by
    rw [base,Real.rpow_zero,one_mul]; exact one_le_pow₀ (by exact_mod_cast ho.pos)
  have h := aggregate (x := x) (u := reduced β r q K) (w := expense r q k)
    (f := fun X => ENNReal.ofReal (joinCap L (fun Y => (reduced β r q K Y).toReal)
      (fun Y => (expense r q k Y).toReal) x B X))
    ho hb.2 hx₀ hp zero_le_one (ENNReal.toReal_nonneg (a := d))
    (reduced_off hs) (fun _ => expense_off hk r q) (reduced_bound hβ hn)
    (ENNReal.ofReal_toReal hu).symm.le (fun _ _ => le_rfl)
  rw [base,Real.rpow_zero,one_mul,ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (show d ≠ ⊤ from hu),mul_comm] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h zero_le)
  rw [← polymerNorm_mul]
  exact polymerNorm_mono_poly fun X _ => difference_local H ho hs hk hx hr he hq hu hβ hβ' hn X

end
end ConformalPhi4.BMS.Fill
