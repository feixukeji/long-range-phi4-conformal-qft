import ConformalPhi4.WardUnitSum
import ConformalPhi4.WardMerge

/-! The actual unit and its correction in the canonical anchored space. -/
open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Unit
noncomputable section
open Flow Flow.FC Tiling Step Cluster Polymer Extraction ActBound Ins Classical
set_option maxHeartbeats 800000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {B X Y Λ : Finset Blk} {h t κ β : ℝ}
  {K : ∀ X, Activity σ hσ X} {v : ∀ l : Blk, Field σ hσ {l} → ℂ}

def cell (v : ∀ l : Blk, Field σ hσ {l} → ℂ) (φ : Field σ hσ X) (l : Blk) : ℂ :=
  if hl : l ∈ X then v l (restrictField (singleton_subset_iff.mpr hl) φ) else 1

def eval (F : RemainderData σ hσ) (φ : Field σ hσ Λ) (X : Finset Blk) :=
  if hx : X ⊆ Λ then F X (restrictField hx φ) else 0

def pureWeight (v : ∀ l : Blk, Field σ hσ {l} → ℂ) (B : Finset Blk) : RemainderData σ hσ :=
  fun X φ => if X = B then ∏ l ∈ B, cell v φ l else 0

def correction (L : ℕ) (v : ∀ l : Blk, Field σ hσ {l} → ℂ)
    (K : ∀ X, Activity σ hσ X) (B : Finset Blk) : RemainderData σ hσ :=
  fun X φ => ∑ 𝒜 ∈ families L B X,
    (∏ Y ∈ 𝒜, readSub K Y φ) * ∏ l ∈ B \ U 𝒜, cell v φ l

def mark (L : ℕ) (v : ∀ l : Blk, Field σ hσ {l} → ℂ)
    (K : ∀ X, Activity σ hσ X) (B : Finset Blk) : RemainderData σ hσ :=
  pureWeight v B + correction L v K B

lemma families_eq (hx : X ⊆ Λ) :
    families L B X = (fat (Tch L) Λ B).filter (fun 𝒜 => B ∪ U 𝒜 = X ∧ 𝒜.Nonempty) := by
  ext 𝒜
  simp only [families,fat,mem_filter,mem_fams]
  refine ⟨fun ⟨⟨⟨h,ha⟩,hb⟩,he⟩ => ⟨⟨⟨fun Y hy => (h Y hy).trans hx,ha⟩,hb⟩,he⟩,
    fun ⟨⟨⟨_,ha⟩,hb⟩,he,hn⟩ => ⟨⟨⟨fun Y hy x hx' => ?_,ha⟩,hb⟩,he,hn⟩⟩
  exact he ▸ mem_union_right _ (mem_U.mpr ⟨Y,hy,hx'⟩)

lemma eval_cell (φ : Field σ hσ Λ) (hx : X ⊆ Λ) {l : Blk} (hl : l ∈ X) :
    cell v (restrictField hx φ) l = cell v φ l := by
  rw [cell,cell,dif_pos hl,dif_pos (hx hl)]; rfl

lemma eval_sub (φ : Field σ hσ Λ) (hx : X ⊆ Λ) (hy : Y ⊆ X) :
    readSub K Y (restrictField hx φ) = readSub K Y φ := by
  rw [readSub,readSub,dif_pos hy,dif_pos (hy.trans hx)]; rfl

theorem eval_mark (φ : Field σ hσ Λ) (hx : X ⊆ Λ) :
    eval (mark L v K B) φ X =
      unitA (Tch L) Λ (cell v φ) (fun Y => readSub K Y φ) B X := by
  rw [eval,dif_pos hx,mark,Pi.add_apply,Pi.add_apply,pureWeight,correction,unitA_split,← families_eq hx]
  congr 1
  · split_ifs with he
    · subst X
      exact prod_congr rfl fun _ hl => eval_cell φ hx hl
    · rfl
  refine sum_congr rfl fun 𝒜 ha => ?_
  obtain ⟨ha₁,ha₂,_⟩ := info ha
  rw [mul_comm]
  exact congrArg₂ (· * ·)
    (prod_congr rfl fun l hl => eval_cell φ hx (ha₂ ▸ mem_union_left _ (mem_sdiff.mp hl).1))
    (prod_congr rfl fun Y hy => eval_sub φ hx (mem_polys.mp (ha₁ Y hy).1).1)

theorem insert_mark (ho : Odd L) (hb : B ⊆ Λ) (φ : Field σ hσ Λ) :
    insertOne (Tch L) Λ (cell v φ) (fun Y => readSub K Y φ) (eval (mark L v K B) φ) =
      gasOn (Tch L) Λ (cell v φ) (fun Y => readSub K Y φ) := by
  rw [gas_unit (tch_refl ho.pos) (fun _ _ => tch_symm) hb,insertOne]
  exact sum_congr rfl fun X hx => by rw [eval_mark φ (mem_powerset.mp hx)]

theorem correction_support (hb : IsPoly L 0 B)
    (hs : SupportedOnPolymers L 0 (fun X => K X)) :
    SupportedOnPolymers L 0 (correction L v K B) := by
  intro X hx φ
  apply sum_eq_zero
  intro 𝒜 ha
  obtain ⟨ha₁,ha₂,_⟩ := info ha
  by_cases hc : Conn (Tch L) X
  · have hn : ¬ ∀ l ∈ X, l.lev = 0 := fun h => hx ⟨hc,h⟩
    push Not at hn
    obtain ⟨l,hl,hn⟩ := hn
    rw [← ha₂] at hl
    rcases mem_union.mp hl with hl|hl
    · exact False.elim (hn (hb.2 _ hl))
    obtain ⟨Y,hy,hm⟩ := mem_U.mp hl
    have hg : readSub K Y φ = 0 := by
      rw [readSub,dif_pos (mem_polys.mp (ha₁ Y hy).1).1]
      exact hs _ (fun h => hn (h.2 _ hm)) _
    rw [prod_eq_zero hy hg,zero_mul]
  · have hn (Y) (hy : ¬ Conn (Tch L) Y) : readSub K Y φ = 0 := by
      unfold readSub
      split
      · exact hs _ (fun h => hy h.1) _
      · rfl
    rw [disconnected hn hb.1 hc ha,zero_mul]

theorem correction_off (hn : ¬ B ⊆ X) (φ : Field σ hσ X) : correction L v K B X φ = 0 :=
  sum_eq_zero fun _ ha => False.elim (hn ((info ha).2.1 ▸ subset_union_left))

def Good (B : Finset Blk) (h t : ℝ) (v : ∀ l : Blk, Field σ hσ {l} → ℂ) : Prop :=
  ∀ l ∈ B, Regular (v l) ∧ ∀ φ, fieldJet h (v l) φ ≤ 2 ∧ fieldJet t (v l) φ ≤ 2

lemma Good.cell_regular (H : Good B h t v) {l : Blk} (hl : l ∈ B) (X : Finset Blk) :
    Regular (fun φ : Field σ hσ X => cell v φ l) := by
  by_cases hx : l ∈ X
  · simp only [cell,dif_pos hx]
    exact (H l hl).1.restrict _
  · simp only [cell,dif_neg hx]; exact Regular.const _

theorem Good.correction_regular (H : Good B h t v) (X) : Regular (correction L v K B X) :=
  Regular.sum _ fun 𝒜 _ => (Regular.prod 𝒜 fun Y _ => readSub_regular K Y X).mul
    (Regular.prod _ fun _ hl => H.cell_regular (mem_sdiff.mp hl).1 X)

lemma Good.product_jet (H : Good B h t v) {r : ℝ} (hr : 0 ≤ r) (he : r = h ∨ r = t)
    (hy : Y ⊆ B) (φ : Field σ hσ X) :
    fieldJet r (fun ψ => ∏ l ∈ Y, cell v ψ l) φ ≤ 2^B.card := by
  refine (fieldJet_prod_le hr _ (fun l hl => H.cell_regular (hy hl) X) φ).trans ?_
  refine le_trans (b := ∏ _l ∈ Y, (2:ℝ≥0∞)) (prod_le_prod' fun l hl => ?_) ?_
  · by_cases hx : l ∈ X
    · simp only [cell,dif_pos hx]
      refine (fieldJet_restrict_le (H _ (hy hl)).1 _ _ _).trans ?_
      rcases he with rfl|rfl
      · exact ((H _ (hy hl)).2 _).1
      · exact ((H _ (hy hl)).2 _).2
    · simp only [cell,dif_neg hx]
      exact (fieldJet_const_le φ r 1).trans (by norm_num)
  · rw [prod_const]
    exact pow_le_pow_right₀ (by norm_num) (card_le_card hy)


lemma Good.correction_local (H : Good B h t v) (ho : Odd L)
    {r : ℝ} (hr : 0 ≤ r) (he : r = h ∨ r = t) {q : Option ℝ}
    (hq : ∀ a, q = some a → 0 ≤ a) (X) :
    localCost r q (correction L v K B X) ≤
      ∑ 𝒜 ∈ families L B X, (2:ℝ≥0∞)^B.card * ∏ Y ∈ 𝒜, localCost r q (K Y) := by
  have hu (𝒜 : Finset (Finset Blk)) := Regular.prod 𝒜 fun Y _ => readSub_regular K Y X
  have hv (𝒜 : Finset (Finset Blk)) := Regular.prod (B \ U 𝒜) fun l hl =>
    H.cell_regular (l := l) (mem_sdiff.mp hl).1 X
  refine (localCost_sum (families L B X) (fun 𝒜 _ => (hu 𝒜).mul (hv 𝒜)) r q).trans
    (sum_le_sum fun 𝒜 ha => ?_)
  have hp (Y) (hy : Y ∈ 𝒜) := (mem_polys.mp ((info ha).1 Y hy).1).1
  have hw (φ : Field σ hσ X) := H.product_jet hr he (show B \ U 𝒜 ⊆ B from sdiff_subset) φ
  rw [mul_comm]
  cases q with
  | some a =>
    have hd : (↑𝒜 : Set (Finset Blk)).PairwiseDisjoint id := by
      have hF := (mem_fams.mp (mem_filter.mp (mem_filter.mp ha).1).1).2
      intro Y hy Z hz hne
      exact apart_disjoint (tch_refl ho.pos) (hF.2 Y hy Z hz hne)
    exact (fieldNorm_mul_bounded (hu 𝒜) (hv 𝒜) hr a hw).trans
      (mul_le_mul_of_nonneg_right (fieldNorm_disjoint K hr (hq _ rfl) 𝒜 hd (U_sub hp)) zero_le)
  | none =>
    refine (fieldJet_mul_le (hu 𝒜) (hv 𝒜) hr 0).trans (mul_le_mul ?_ (hw 0) zero_le zero_le)
    refine (fieldJet_prod_le hr 𝒜 (fun Y _ => readSub_regular K Y X) 0).trans
      (prod_le_prod' fun Y hy => ?_)
    simp only [readSub,dif_pos (hp Y hy)]
    exact (fieldJet_restrict_le (show Regular (K Y).toFun from ⟨_,rfl⟩) _ r 0).trans_eq
      (by rw [map_zero]; rfl)

theorem Good.correction_cost (H : Good B h t v) (ho : Odd L)
    (hb : IsPoly L 0 B) (h8 : B.card ≤ 8) (hs : SupportedOnPolymers L 0 (fun X => K X))
    {r : ℝ} (hr : 0 ≤ r) (he : r = h ∨ r = t) {q : Option ℝ}
    (hq : ∀ a, q = some a → 0 ≤ a) (hβ : 0 ≤ β) (hsmall : 216 * β ≤ 1)
    (hn : globalCost L 0 0 r q (fun X => K X) ≤ ENNReal.ofReal β) :
    globalCost L 0 0 r q (correction L v K B) ≤
      polymerWeight L 0 B * ENNReal.ofReal (2^8 * (432 * β)) := by
  refine cost ho hb.2 h8 ?_ hβ hsmall hn (fun X _ => H.correction_local ho hr he hq X)
  intro Y hy
  have hz : (K Y).toFun = fun _ => 0 := funext (hs Y hy)
  dsimp only
  rw [hz]
  cases q <;> simp [localCost,fieldNorm,zeroFieldNorm]

lemma pure_cost (H : Good B h t v) {r : ℝ} (hr : 0 ≤ r) (he : r = h ∨ r = t)
    {q : Option ℝ} (hq : ∀ a, q = some a → 0 ≤ a) :
    globalCost L 0 0 r q (pureWeight v B) ≤ polymerWeight L 0 B * 2^B.card := by
  refine iSup_le fun x => ?_
  let I := {X : Finset Blk // IsPoly L 0 X ∧ x.val ∈ X}
  let f := fun X : I => polymerWeight L 0 X.val * localCost r q (pureWeight v B X.val)
  have hz (X : I) (hn : X.val ≠ B) : f X = 0 := by
    have hz : pureWeight v B X.val = fun _ => 0 := funext fun _ => if_neg hn
    cases q <;> simp [f,localCost,hz,zeroFieldNorm,fieldNorm]
  by_cases hb : IsPoly L 0 B ∧ x.val ∈ B
  · let b : I := ⟨B,hb⟩
    change ∑' X : I, f X ≤ _
    rw [tsum_eq_single b (fun X hn => hz X fun h => hn (Subtype.ext h))]
    change polymerWeight L 0 B * localCost r q (pureWeight v B B) ≤ _
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    have hw : pureWeight v B B = fun φ => ∏ l ∈ B, cell v φ l := funext fun _ => if_pos rfl
    rw [hw]
    cases q with
    | none => exact H.product_jet hr he (Subset.refl B) _
    | some a =>
      refine fieldNorm_le_of_jet fun φ => (H.product_jet hr he (Subset.refl B) φ).trans
        (le_mul_of_one_le_right zero_le (ENNReal.one_le_ofReal.mpr ?_))
      exact Real.one_le_exp (mul_nonneg (hq _ rfl)
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> simp))
  · have hf (X : I) := hz X fun h => hb (h ▸ X.property)
    change ∑' X : I, f X ≤ _
    simp [hf]


theorem Good.pure_anchored (H : Good B h t v) (hb : IsPoly L 0 B)
    {y : Blk} (hy : y ∈ B) (hh : 0 ≤ h) (ht : 0 ≤ t) (hk : 0 ≤ κ) :
    Anchored L h t κ y (pureWeight v B) := by
  have hn : polymerWeight L 0 B * 2^B.card ≠ ⊤ := by unfold polymerWeight; finiteness
  refine ⟨fun X hx _ => if_neg (fun he : X = B => hx (he.symm ▸ hb)),
    fun X hx _ => if_neg (fun he : X = B => hx (he.symm ▸ hy)),fun X => ?_,
    ne_top_of_le_ne_top hn (pure_cost H hh (.inl rfl) (q := some κ) (by simpa)),
    ne_top_of_le_ne_top hn (pure_cost H ht (.inr rfl) (q := none) (by simp))⟩
  by_cases hx : X = B
  · rw [show pureWeight v B X = fun φ => ∏ l ∈ B, cell v φ l from funext fun _ => if_pos hx]
    exact Regular.prod B (fun _ hl => H.cell_regular hl X)
  rw [show pureWeight v B X = fun _ => 0 from funext fun _ => if_neg hx]
  exact Regular.const _

theorem Good.correction_anchored (H : Good B h t v) (ho : Odd L) (hb : IsPoly L 0 B)
    (h8 : B.card ≤ 8) {y : Blk} (hy : y ∈ B) (hh : 0 ≤ h) (ht : 0 ≤ t) (hk : 0 ≤ κ)
    (hs : SupportedOnPolymers L 0 (fun X => K X))
    {a b : ℝ} (ha : 0 ≤ a) (hb' : 0 ≤ b) (h₁ : 216*a ≤ 1) (h₂ : 216*b ≤ 1)
    (hf : globalFieldNorm L 0 0 h κ (fun X => K X) ≤ ENNReal.ofReal a)
    (hz : globalZeroNorm L 0 0 t (fun X => K X) ≤ ENNReal.ofReal b) :
    Anchored L h t κ y (correction L v K B) := by
  have hn (d : ℝ) : polymerWeight L 0 B * ENNReal.ofReal (2^8 * (432*d)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  exact ⟨correction_support hb hs,fun X hx => correction_off (fun h => hx (h hy)),
    H.correction_regular,
    ne_top_of_le_ne_top (hn a) (H.correction_cost ho hb h8 hs hh (.inl rfl) (q := some κ)
      (by simpa) ha h₁ hf),
    ne_top_of_le_ne_top (hn b) (H.correction_cost ho hb h8 hs ht (.inr rfl) (q := none)
      (by simp) hb' h₂ hz)⟩

end
end ConformalPhi4.BMS.Unit
