import ConformalPhi4.WardFillTerm

/-! Weighted sum for an enlarged contact insertion. This works at
any weight for which a single block costs at least one. -/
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
variable {p b c : ℝ}

lemma rooted (p : ℝ) (a : Finset Blk → ℝ≥0∞) (S : Finset (Finset Blk))
    (hs : ∀ X ∈ S, IsPoly L 0 X ∧ x ∈ X) :
    ∑ X ∈ S, polymerWeight L p X * a X ≤ polymerNorm L 0 p a := by
  rcases S.eq_empty_or_nonempty with rfl|⟨X,hX⟩
  · simp
  have hy := (hs X hX).1.2 x (hs X hX).2
  let I := {X : Finset Blk // IsPoly L 0 X ∧ x ∈ X}
  let f (X : I) := polymerWeight L p X.val * a X.val
  let g : S → I := fun t => ⟨t.val,hs _ t.property⟩
  have h := ENNReal.sum_le_tsum (f := f) (S.attach.image g)
  have hg : Function.Injective g := fun _ _ he => Subtype.ext (congrArg (fun z : I => z.val) he)
  rw [sum_image (fun _ _ _ _ he => hg he)] at h
  rw [← sum_attach]
  exact h.trans (le_iSup (fun x : {x : Blk // x.lev = 0} =>
    ∑' X : {X : Finset Blk // IsPoly L 0 X ∧ x.val ∈ X}, polymerWeight L p X.val * a X.val)
    ⟨x,hy⟩)


def base (L : ℕ) (p : ℝ) := (2:ℝ)^p * (L:ℝ)^5

lemma weight_base (L : ℕ) (p : ℝ) (X : Finset Blk) :
    polymerWeight L p X = ENNReal.ofReal (base L p ^ X.card) := by
  rw [polymerWeight,base,mul_pow,Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),pow_mul]

lemma root_bound {f : Finset Blk → ℝ≥0∞} (hb : 0 ≤ b)
    (hzero : ∀ X, ¬ IsPoly L 0 X → f X = 0)
    (hf : polymerNorm L 0 p f ≤ ENNReal.ofReal b) (Λ : Finset Blk) :
    RootBound Λ (base L p) (fun X => (f X).toReal) b := by
  have hn : 0 ≤ base L p := by unfold base; positivity
  refine ⟨fun _ => ENNReal.toReal_nonneg,fun x _ => ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff hb).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun X _ => mul_nonneg (pow_nonneg hn _) ENNReal.toReal_nonneg)]
  rw [← sum_filter_of_ne (p := IsPoly L 0) (fun Y _ hy => by
    by_contra h; exact hy (by simp [hzero Y h]))]
  refine (sum_le_sum (g := fun X => polymerWeight L p X * f X) fun X _ => ?_).trans
    ((rooted (x := x) p f _ (fun Y hy => ⟨(mem_filter.mp hy).2,
      (mem_filter.mp (mem_filter.mp hy).1).2⟩)).trans hf)
  rw [ENNReal.ofReal_mul (pow_nonneg hn _),weight_base]
  exact mul_le_mul_of_nonneg_left ENNReal.ofReal_toReal_le zero_le

include ho in
theorem aggregate {f u w : Finset Blk → ℝ≥0∞} (hB : ∀ i ∈ B, i.lev = 0)
    (hx : x.lev = 0) (hp : 1 ≤ base L p) (hβ : 0 ≤ β) (hc : 0 ≤ c)
    (hu : ∀ X, ¬ IsPoly L 0 X → u X = 0) (hw : ∀ X, ¬ IsPoly L 0 X → w X = 0)
    (hn : polymerNorm L 0 p u ≤ ENNReal.ofReal β)
    (hd : polymerNorm L 0 p w ≤ ENNReal.ofReal c)
    (hf : ∀ X, IsPoly L 0 X → f X ≤ ENNReal.ofReal
      (joinCap L (fun X => (u X).toReal) (fun Y => (w Y).toReal) x B X)) :
    polymerNorm L 0 p f ≤ ENNReal.ofReal (c * unitPrice (base L p) β B.card) := by
  refine iSup_le fun y => ?_
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  let V := S.image Subtype.val
  let Λ := insert x (B ∪ V.biUnion id)
  have hv (X) (h : X ∈ V) : IsPoly L 0 X := by
    obtain ⟨Y,_,rfl⟩ := mem_image.mp h
    exact Y.property.1
  have hΛ (l) (hl : l ∈ Λ) : l.lev = 0 := by
    rcases mem_insert.mp hl with rfl|h
    · exact hx
    rcases mem_union.mp h with h|h
    · exact hB _ h
    obtain ⟨Y,hy,h'⟩ := mem_biUnion.mp h
    exact (hv Y hy).2 _ h'
  have h := join_total ho hΛ hp (root_bound hβ hu hn Λ) hβ (root_bound hc hw hd Λ)
    x (mem_insert_self _ _) B (fun i hi => mem_insert_of_mem (mem_union_left _ hi)) V
    (fun X hX i hi => mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr ⟨X,hX,hi⟩)))
  have hb := zero_le_one.trans hp
  have he := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_sum_of_nonneg (fun Y _ => mul_nonneg (pow_nonneg hb _)
    (joinCap_nonneg (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg) _ _))] at he
  unfold V at he
  rw [sum_image (fun _ _ _ _ h => Subtype.ext h)] at he
  refine (sum_le_sum fun Y _ => ?_).trans he
  rw [ENNReal.ofReal_mul (pow_nonneg hb _),weight_base]
  exact mul_le_mul_of_nonneg_left (hf _ Y.property.1) zero_le

end
end ConformalPhi4.BMS.Fill
