import ConformalPhi4.WardFillCost
import ConformalPhi4.WardDistance
import ConformalPhi4.WardIteration

/-! A one-weight trade at the contact restriction. In particular the
ordinary norm can be used on the output if the incoming mark was
estimated at weight one on the previous step. -/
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

include hx hb in
lemma trade (ho : Odd L) (p r : ℝ) (q : Option ℝ) {d : ℝ}
    (hd : d = 0 ∨ BlockGap B {x} d) :
    polymerNorm L 0 p (restricted L r q k B) ≤
      ENNReal.ofReal ((2:ℝ)^(-d/2)) * globalCost L 0 (p+1) r q (fun X => k X) := by
  rcases hd with rfl|hd
  · simp only [neg_zero,zero_div,Real.rpow_zero,ENNReal.ofReal_one,one_mul]
    refine le_trans ?_ (polymerNorm_weight_mono (by linarith : p ≤ p+1)
      (fun X => localCost r q (k X)))
    refine polymerNorm_mono_poly fun X _ => ?_
    unfold restricted; split; exact zero_le; exact le_rfl
  have h := contact_distance ho.pos hb.2 (singleton_nonempty x) hd (p+1)
    (fun Y => expense r q k Y)
  rw [add_sub_cancel_right] at h
  refine h fun Y _ hn => singleton_subset_iff.mpr ?_
  by_contra h
  have hz : (k Y).toFun = fun _ => 0 := funext (hx Y h)
  apply hn
  cases q <;> simp [expense,localCost,hz,fieldNorm,zeroFieldNorm]

include H ho hs hk hb hx hr he hq hu in
theorem restricted_cost (hx₀ : x.lev = 0) (hp : 1 ≤ base L p) (hp' : p ≤ 0)
    (hβ : 0 ≤ β) (hn : globalCost L 0 0 r q (fun X => K X) ≤ ENNReal.ofReal β) :
    globalCost L 0 p r q (join L v K k B) ≤
      ENNReal.ofReal (unitPrice (base L p) β B.card) * polymerNorm L 0 p (restricted L r q k B) := by
  let d := polymerNorm L 0 p (restricted L r q k B)
  have he' : d ≤ globalCost L 0 0 r q (fun X => k X) := by
    refine le_trans ?_ (polymerNorm_weight_mono hp' (fun X => localCost r q (k X)))
    refine polymerNorm_mono_poly fun X _ => ?_
    unfold restricted; split; exact zero_le; exact le_rfl
  have hd := ne_top_of_le_ne_top hu he'
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hn
  refine (cost (p := p) H ho hs hk hb hx hr he hq hf hu hx₀ hp hβ ENNReal.toReal_nonneg
    ((polymerNorm_weight_mono hp' _).trans hn) (ENNReal.ofReal_toReal hd).symm.le).trans_eq ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hd,mul_comm]

include H ho hs hk hb hx hr he hq hu in
theorem distance (hx₀ : x.lev = 0) (hp : 1 ≤ base L p) (hp' : p ≤ 0)
    (hβ : 0 ≤ β) (hn : globalCost L 0 0 r q (fun X => K X) ≤ ENNReal.ofReal β)
    {d : ℝ} (hd : d = 0 ∨ BlockGap B {x} d) :
    globalCost L 0 p r q (join L v K k B) ≤
      ENNReal.ofReal (unitPrice (base L p) β B.card * (2:ℝ)^(-d/2)) *
        globalCost L 0 (p+1) r q (fun X => k X) := by
  have ha : 0 ≤ base L p := zero_le_one.trans hp
  rw [ENNReal.ofReal_mul (by unfold unitPrice; positivity),mul_assoc]
  exact (restricted_cost H ho hs hk hb hx hr he hq hu hx₀ hp hp' hβ hn).trans
    (mul_le_mul_of_nonneg_left (trade hb hx ho p r q hd) zero_le)

end
end ConformalPhi4.BMS.Fill
