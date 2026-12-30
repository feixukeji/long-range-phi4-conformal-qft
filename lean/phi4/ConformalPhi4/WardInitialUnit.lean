import ConformalPhi4.WardFillOrbit

/-! Uniform costs of the initial unit for an arbitrary fixed connected
anchor, with no eight-block restriction. -/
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

include H ho hs hr he hq in
lemma unit_local_cost (hn : globalCost L 0 0 r q (fun X => K X) ≤ ENNReal.ofReal 1) (X) :
    localCost r q (BMS.Unit.mark L v K B X) ≤
      ENNReal.ofReal (unitCap L (fun W => (expense r q K W).toReal) B X) := by
  have heq : BMS.Unit.mark L v K B X = fun φ =>
      ∑ C ∈ (fat (Tch L) X B).filter (fun C => B ∪ U C = X),
        (∏ W ∈ C, readSub K W φ) * ∏ l ∈ B \ U C, cell v φ l := by
    funext φ
    have e := eval_mark (K := K) (v := v) (L := L) (B := B) φ (Subset.refl X)
    rw [BMS.Unit.eval,dif_pos (Subset.refl _)] at e
    refine e.trans (sum_congr rfl fun C _ => mul_comm _ _)
  have h₁ (W) : ENNReal.ofReal (expense r q K W).toReal = expense r q K W :=
    ENNReal.ofReal_toReal (expense_finite ho hs (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hn) _)
  have hreg (C) : Regular (fun φ : Field σ hσ X =>
      (∏ W ∈ C, readSub K W φ) * ∏ l ∈ B \ U C, cell v φ l) :=
    (Regular.prod C (fun W _ => readSub_regular K W X)).mul (Regular.prod _
      (fun i hi => H.cell_regular (Finset.mem_sdiff.mp hi).1 X))
  rw [heq,unitCap,ENNReal.ofReal_sum_of_nonneg (fun C _ => mul_nonneg (by positivity)
    (prod_nonneg (fun _ _ => ENNReal.toReal_nonneg)))]
  refine (localCost_sum _ (fun C _ => hreg C) r q).trans (sum_le_sum fun C hc => ?_)
  obtain ⟨hs',hF⟩ := mem_fams.mp (mem_filter.mp (mem_filter.mp hc).1).1
  have hp : (↑C : Set (Finset Blk)).PairwiseDisjoint id := fun W hw V hv h =>
    apart_disjoint (tch_refl ho.pos) (hF.2 W hw V hv h)
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => ENNReal.toReal_nonneg),mul_comm]
  simp_rw [h₁]
  exact H.disjoint_cost hr he hq sdiff_subset C hp (U_sub hs')

include H ho hs hb hr he hq in
theorem unit_global_weight (hp : 0 ≤ p) (hn : globalCost L 0 p r q (fun X => K X) ≤ ENNReal.ofReal 1) :
    globalCost L 0 p r q (BMS.Unit.mark L v K B) ≤ ENNReal.ofReal (unitPrice (base L p) 1 B.card) := by
  let u (X) := (expense r q K X).toReal
  have h₁ : 1 ≤ base L p := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow one_le_two hp) (one_le_pow₀ (by exact_mod_cast ho.pos))
  have hn' : globalCost L 0 0 r q (fun X => K X) ≤ ENNReal.ofReal 1 :=
    (polymerNorm_weight_mono hp _).trans hn
  refine iSup_le fun y => ?_
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  let V := S.image Subtype.val
  let Λ := B ∪ V.biUnion id
  have hv (X) (h : X ∈ V) : IsPoly L 0 X := by
    obtain ⟨Y,_,rfl⟩ := mem_image.mp h
    exact Y.property.1
  have hΛ (l) (hl : l ∈ Λ) : l.lev = 0 := by
    rcases mem_union.mp hl with h|h
    · exact hb.2 _ h
    obtain ⟨Y,hy,h'⟩ := mem_biUnion.mp h
    exact (hv Y hy).2 _ h'
  have ht : RootBound Λ (base L p) u 1 := by
    exact root_bound zero_le_one (fun _ h => expense_off hs r q h) hn Λ
  have h := unit_total ho hΛ h₁ ht zero_le_one B subset_union_left V (fun X hX i hi =>
    mem_union_right _ (mem_biUnion.mpr ⟨X,hX,hi⟩))
  have hh := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_sum_of_nonneg (fun X _ => mul_nonneg (by positivity)
    (unitCap_nonneg ht.nonneg _ _))] at hh
  unfold V at hh
  rw [sum_image (fun _ _ _ _ h => Subtype.ext h)] at hh
  refine (sum_le_sum fun Y _ => ?_).trans hh
  rw [ENNReal.ofReal_mul (pow_nonneg (zero_le_one.trans h₁) _),weight_base]
  exact mul_le_mul_of_nonneg_left (unit_local_cost H ho hs hr he hq hn' _) zero_le

include H ho hs hb hr he hq in
theorem unit_global_cost (hn : globalCost L 0 0 r q (fun X => K X) ≤ ENNReal.ofReal 1) :
    globalCost L 0 0 r q (BMS.Unit.mark L v K B) ≤ ENNReal.ofReal (unitPrice ((L:ℝ)^5) 1 B.card) := by
  simpa only [base,Real.rpow_zero,one_mul] using
    unit_global_weight H ho hs hb hr he hq le_rfl hn

end
end ConformalPhi4.BMS.Fill
