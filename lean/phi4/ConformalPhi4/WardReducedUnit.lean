import ConformalPhi4.WardInitialUnit

/-! Removing at least one background factor on an arbitrary fixed
region. The root bound is applied to the divided expenses. -/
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

def reduced (β : ℝ) (r : ℝ) (q : Option ℝ) (K : ∀ X, Activity σ hσ X) (X) :=
  ENNReal.ofReal β⁻¹ * expense r q K X

include hs in
lemma reduced_off (X) (hX : ¬ IsPoly L 0 X) : reduced β r q K X = 0 := by
  rw [reduced,expense_off hs _ _ hX,mul_zero]

include hn hβ in
lemma reduced_bound : polymerNorm L 0 0 (reduced β r q K) ≤ ENNReal.ofReal 1 := by
  unfold reduced
  rw [polymerNorm_mul]
  refine (mul_le_mul_of_nonneg_left hn zero_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ hβ.ne']

include ho hs hβ hβ' hn in
lemma divided_cap (B X : Finset Blk) :
    ∑ C ∈ families L B X, (2:ℝ≥0∞)^B.card * ∏ Y ∈ C, expense r q K Y ≤
      ENNReal.ofReal β * ENNReal.ofReal
        (unitCap L (fun Y => (reduced β r q K Y).toReal) B X) := by
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hn
  have he (Y) : ENNReal.ofReal (reduced β r q K Y).toReal = reduced β r q K Y :=
    ENNReal.ofReal_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (expense_finite ho hs hf Y))
  have hr' (Y) : ENNReal.ofReal β * reduced β r q K Y = expense r q K Y := by
    rw [reduced,← mul_assoc,← ENNReal.ofReal_mul hβ.le,mul_inv_cancel₀ hβ.ne',ENNReal.ofReal_one,one_mul]
  rw [unitCap,ENNReal.ofReal_sum_of_nonneg (fun C _ =>
    mul_nonneg (by positivity) (prod_nonneg fun _ _ => ENNReal.toReal_nonneg)),mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset (show families L B X ⊆ _ from fun C hc =>
    mem_filter.mpr ⟨(mem_filter.mp hc).1,(mem_filter.mp hc).2.1⟩))
  refine sum_le_sum fun C hc => ?_
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat,ENNReal.ofReal_prod_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
  simp_rw [he]
  have hp := pow_le_of_le_one (a := ENNReal.ofReal β) zero_le
    (ENNReal.ofReal_le_one.mpr hβ') (card_ne_zero.mpr (info hc).2.2)
  have heq : (∏ Y ∈ C, expense r q K Y) =
      ENNReal.ofReal β ^ C.card * ∏ Y ∈ C, reduced β r q K Y := by
    rw [← prod_const,← prod_mul_distrib]
    exact prod_congr rfl fun _ _ => (hr' _).symm
  rw [heq,mul_left_comm (ENNReal.ofReal β)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp zero_le) zero_le

include H ho hs hb hr he hq hβ hβ' hn in
theorem correction_any :
    globalCost L 0 0 r q (BMS.Unit.correction L v K B) ≤
      ENNReal.ofReal β * ENNReal.ofReal (unitPrice ((L:ℝ)^5) 1 B.card) := by
  let u := fun W => (reduced β r q K W).toReal
  have h₁ : 1 ≤ base L 0 := by
    rw [base,Real.rpow_zero,one_mul]; exact one_le_pow₀ (by exact_mod_cast ho.pos)
  have heq : (L:ℝ)^5 = base L 0 := by rw [base,Real.rpow_zero,one_mul]
  rw [heq]
  let f := fun X => ENNReal.ofReal (unitCap L u B X)
  refine le_trans (b := ENNReal.ofReal β * polymerNorm L 0 0 f) ?_
    (mul_le_mul_of_nonneg_left ?_ zero_le)
  · rw [← polymerNorm_mul]
    exact polymerNorm_mono_poly fun X _ => (H.correction_local ho hr he hq X).trans
      (divided_cap ho hs hβ hβ' hn B X)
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
  have ht : RootBound Λ (base L 0) u 1 := by
    exact root_bound zero_le_one (reduced_off hs) (reduced_bound hβ hn) Λ
  have h := unit_total ho hΛ h₁ ht zero_le_one B subset_union_left V (fun X hX i hi =>
    mem_union_right _ (mem_biUnion.mpr ⟨X,hX,hi⟩))
  have hh := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_sum_of_nonneg (fun X _ => mul_nonneg (by positivity)
    (unitCap_nonneg ht.nonneg _ _))] at hh
  unfold V at hh
  rw [sum_image (fun _ _ _ _ h => Subtype.ext h)] at hh
  refine (sum_le_sum fun Y _ => ?_).trans hh
  rw [ENNReal.ofReal_mul (pow_nonneg (zero_le_one.trans h₁) _),weight_base]

end
end ConformalPhi4.BMS.Fill
