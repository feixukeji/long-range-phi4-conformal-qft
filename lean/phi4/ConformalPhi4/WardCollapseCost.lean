import ConformalPhi4.WardCollapse

/-! Relative cost of collapsing a marked block. Incorporate the distinguished
block into the disjoint product, keeping its full weighted norm. -/
open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Unit
noncomputable section
open Flow Flow.FC Tiling Step Cluster Polymer Extraction ActBound Ins Classical
set_option maxHeartbeats 800000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {B X Y Λ : Finset Blk} {h t κ β : ℝ}
  {K : ∀ X, Activity σ hσ X} {v : ∀ l : Blk, Field σ hσ {l} → ℂ}

lemma Good.disjoint_cost (H : Good B h t v) {r : ℝ} (hr : 0 ≤ r) (he : r = h ∨ r = t)
    {q : Option ℝ} (hq : ∀ a, q = some a → 0 ≤ a) (hy : Y ⊆ B)
    (𝒜 : Finset (Finset Blk)) (hd : (↑𝒜 : Set (Finset Blk)).PairwiseDisjoint id) (hu : U 𝒜 ⊆ X) :
    localCost r q (fun φ : Field σ hσ X =>
      (∏ W ∈ 𝒜, readSub K W φ) * ∏ l ∈ Y, cell v φ l) ≤
      (∏ W ∈ 𝒜, localCost r q (K W)) * 2^B.card := by
  have hp := Regular.prod 𝒜 fun W _ => readSub_regular K W X
  have hv := Regular.prod Y fun _ hl => H.cell_regular (hy hl) X
  have hw (φ : Field σ hσ X) := H.product_jet hr he hy φ
  cases q with
  | some a =>
    exact (fieldNorm_mul_bounded hp hv hr a hw).trans
      (mul_le_mul_of_nonneg_right (fieldNorm_disjoint K hr (hq _ rfl) 𝒜 hd hu) zero_le)
  | none =>
    refine (fieldJet_mul_le hp hv hr 0).trans (mul_le_mul ?_ (hw 0) zero_le zero_le)
    refine (fieldJet_prod_le hr 𝒜 (fun W _ => readSub_regular K W X) 0).trans
      (prod_le_prod' fun W hW => ?_)
    have h : W ⊆ X := fun _ hw => hu (mem_U.mpr ⟨W,hW,hw⟩)
    simp only [readSub,dif_pos h]
    exact (fieldJet_restrict_le (show Regular (K W).toFun from ⟨_,rfl⟩) h r 0).trans_eq
      (by rw [map_zero]; rfl)

variable {v' : ∀ l : Blk, Field σ hσ {l} → ℂ} {b : Blk}

lemma Good.collapse_local (H : Good B h t v) (ho : Odd L) (hb : b ∈ B)
    (hv : ∀ l, l ≠ b → v' l = v l) (hw : Regular (v' b))
    {r : ℝ} (hr : 0 ≤ r) (he : r = h ∨ r = t) {q : Option ℝ}
    (hq : ∀ a, q = some a → 0 ≤ a) (X) :
    localCost r q (correction L v' (avoid L b K) B X) ≤
      localCost r q (v' b) * ∑ 𝒜 ∈ families L B X, (2:ℝ≥0∞)^B.card * ∏ Y ∈ 𝒜, localCost r q (K Y) := by
  obtain ⟨w,hw⟩ := hw
  have hcell (l) (hl : l ∈ B) : Regular (fun φ : Field σ hσ X => cell v' φ l) := by
    by_cases h : l = b
    · subst l
      by_cases hx : b ∈ X
      · simp only [cell,dif_pos hx,← hw]
        exact (show Regular w.toFun from ⟨w,rfl⟩).restrict _
      · simp only [cell,dif_neg hx]; exact Regular.const _
    · simp only [cell,hv l h]
      exact (H.cell_regular hl X : Regular (fun φ : Field σ hσ X => cell v φ l))
  rw [mul_sum]
  let F (𝒜 : Finset (Finset Blk)) (φ : Field σ hσ X) :=
    (∏ Y ∈ 𝒜, readSub (avoid L b K) Y φ) * ∏ l ∈ B \ U 𝒜, cell v' φ l
  have hF (𝒜) : Regular (F 𝒜) :=
    (Regular.prod 𝒜 (fun Y _ => readSub_regular _ Y X)).mul
      (Regular.prod _ (fun _ hl => hcell _ (mem_sdiff.mp hl).1))
  refine (localCost_sum (families L B X) (fun 𝒜 _ => hF 𝒜) r q).trans
    (sum_le_sum fun 𝒜 ha => ?_)
  by_cases hd : ∀ Y ∈ 𝒜, Apart (Tch L) {b} Y
  swap
  · push Not at hd
    obtain ⟨Y,hy,hn⟩ := hd
    have hz : F 𝒜 = fun _ => 0 := by
      funext φ
      unfold F; rw [prod_eq_zero hy (avoid_zero hn φ),zero_mul]
    rw [hz]; cases q <;> simp [localCost,fieldNorm,zeroFieldNorm]
  have hs (Y) (hy : Y ∈ 𝒜) : b ∉ Y :=
    fun h => hd Y hy b (mem_singleton_self _) b h (tch_refl ho.pos _)
  have hne (Y) (hy : Y ∈ 𝒜) : Y ≠ {b} := fun h => hs Y hy (by simp [h])
  have hn : ({b} : Finset Blk) ∉ 𝒜 := fun h => hne _ h rfl
  have hm : b ∈ B \ U 𝒜 := mem_sdiff.mpr ⟨hb,fun h => by
    obtain ⟨Y,hy,hb'⟩ := mem_U.mp h
    exact hs Y hy hb'⟩
  have hx : b ∈ X := (info ha).2.1 ▸ mem_union_left _ hb
  let J : ∀ Y, Activity σ hσ Y := Function.update K {b} w
  have hj (φ : Field σ hσ X) : readSub J {b} φ = cell v' φ b := by
    simp only [readSub,dif_pos (singleton_subset_iff.mpr hx),cell,dif_pos hx,J,Function.update_self,hw]
  have hj' (Y) (hy : Y ∈ 𝒜) : J Y = K Y := Function.update_of_ne (hne Y hy) _ _
  let R := (B \ U 𝒜).erase b
  have h₀ : F 𝒜 = fun φ => (∏ Y ∈ insert {b} 𝒜, readSub J Y φ) * ∏ l ∈ R, cell v φ l := by
    funext φ
    have he₁ : (∏ Y ∈ 𝒜, readSub (avoid L b K) Y φ) = ∏ Y ∈ 𝒜, readSub J Y φ := by
      refine prod_congr rfl fun Y hY => ?_
      rw [avoid_sub (hd _ hY)]
      simp only [readSub,hj' Y hY]
    have he₂ : (∏ l ∈ R, cell v' φ l) = ∏ l ∈ R, cell v φ l :=
      prod_congr rfl fun l hl => by simp only [cell,hv l (mem_erase.mp hl).1]
    unfold F; rw [he₁,prod_insert hn,hj,← he₂]
    unfold R
    rw [mul_comm (cell v' φ b),mul_assoc,mul_prod_erase _ _ hm]
  have hf : (↑(insert {b} 𝒜) : Set (Finset Blk)).PairwiseDisjoint id := by
    have hF := (mem_fams.mp (mem_filter.mp (mem_filter.mp ha).1).1).2
    intro Y hy Z hz hne
    rcases mem_insert.mp hy with rfl|hy <;> rcases mem_insert.mp hz with rfl|hz
    · exact (hne rfl).elim
    · exact apart_disjoint (tch_refl ho.pos) (hd Z hz)
    · exact (apart_disjoint (tch_refl ho.pos) (hd Y hy)).symm
    · exact apart_disjoint (tch_refl ho.pos) (hF.2 Y hy Z hz hne)
  have hu : U (insert {b} 𝒜) ⊆ X := U_sub fun Y hy => by
    rcases mem_insert.mp hy with rfl|hy
    · exact singleton_subset_iff.mpr hx
    · exact (mem_polys.mp ((info ha).1 Y hy).1).1
  rw [h₀]
  refine (H.disjoint_cost hr he hq (show R ⊆ B from
    (erase_subset _ _).trans sdiff_subset) _ hf hu).trans_eq ?_
  rw [prod_insert hn,prod_congr (rfl : 𝒜 = 𝒜) (fun Y hy => congrArg
    (fun a : Activity σ hσ Y => localCost r q a) (hj' _ hy)),
    show J {b} = w from Function.update_self ..,hw]
  ac_rfl

theorem Good.collapse_cost (H : Good B h t v) (ho : Odd L) (hb : b ∈ B)
    (hB : IsPoly L 0 B) (h8 : B.card ≤ 8)
    (hv : ∀ l, l ≠ b → v' l = v l) (hw : Regular (v' b))
    (hs : SupportedOnPolymers L 0 (fun X => K X))
    {r : ℝ} (hr : 0 ≤ r) (he : r = h ∨ r = t) {q : Option ℝ}
    (hq : ∀ a, q = some a → 0 ≤ a) (hβ : 0 ≤ β) (hsmall : 216 * β ≤ 1)
    (hn : globalCost L 0 0 r q (fun X => K X) ≤ ENNReal.ofReal β) :
    globalCost L 0 0 r q (correction L v' (avoid L b K) B) ≤
      localCost r q (v' b) * (polymerWeight L 0 B * ENNReal.ofReal (2^8 * (432 * β))) := by
  refine (polymerNorm_mono_poly (fun X _ => H.collapse_local (K := K) ho hb hv hw hr he hq X)).trans ?_
  rw [polymerNorm_mul]
  refine mul_le_mul_of_nonneg_left (cost ho hB.2 h8 ?_ hβ hsmall hn (fun _ _ => le_rfl)) zero_le
  intro Y hy
  have hz : (K Y).toFun = fun _ => 0 := funext (hs Y hy)
  dsimp only
  rw [hz]
  cases q <;> simp [localCost,fieldNorm,zeroFieldNorm]

end
end ConformalPhi4.BMS.Unit
