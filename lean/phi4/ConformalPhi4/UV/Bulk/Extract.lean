import ConformalPhi4.UV.Bulk.Crossing

/-! 有限聚合物上 B10 的非真空部分。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Bulk
open BMS Tiling Classical Extraction Polymer Coupling
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
set_option Elab.async false

variable {Z Y Λ : Finset Blk} {A B : Table Z} {S : Sets} {L n m : ℕ}
    {h d b a κ : ℝ} {φ : Space Z}

def SourcePairs (h d a κ : ℝ) (φ : Space Z) (A B : Table Z) :=
  ∀ Y ⊆ Z, JetPair h d (a * weightOn κ φ Y) φ (fun x => A.K x Y) (fun x => B.K x Y)

abbrev ClusterSet := Finset (Finset Blk ⊕ Finset Blk)

def Ktilde (L : ℕ) (S : Sets) (A : Table Z) (Y : Finset Blk) (x : Space Z) :=
  Kt (Tch L) (A.w x) (A.K x) (A.f x) S Y

def leftCost (n m : ℕ) (a b : ℝ) := times (2^n) (a + jCost m n b)

theorem kt_product (L : ℕ) (H : StablePairs h d b κ φ S A B) (G : SourcePairs h d a κ φ A B)
    (hh : 0 ≤ h) (hd : 0 ≤ d) (hb : 0 ≤ b) (ha : 0 ≤ a) (hk : 0 ≤ κ) (hn : Z.card ≤ n)
    (hm : S.card ≤ m) {R : Sets} (hu : U R ⊆ Z) (hr : (↑R : Set (Finset Blk)).PairwiseDisjoint id) :
    JetPair h d (leftCost n m a b * weightOn κ φ (U R)) φ
      (fun x => ∏ Y ∈ R, Ktilde L S A Y x) (fun x => ∏ Y ∈ R, Ktilde L S B Y x) := by
  have hy (Y) (hY : Y ∈ R) : Y ⊆ Z := fun l hl => hu (mem_U.mpr ⟨Y,hY,hl⟩)
  have hc : R.card ≤ 2^n := by
    have hs : R ⊆ Z.powerset := fun Y hY => mem_powerset.mpr (hy Y hY)
    exact (card_le_card hs).trans (by rw [card_powerset]; exact Nat.pow_le_pow_right (by decide) hn)
  refine (JetPair.prod R hh hd (F := Ktilde L S A) (G := Ktilde L S B)
    (B := fun Y => (a + jCost m n b) * weightOn κ φ Y) ?_).mono hd ?_
  · intro Y hY
    rw [add_mul]
    exact (G Y (hy _ hY)).sub (H.j (L := L) hh hd hb hk hn hm (hy _ hY)) hd
  have he : (∏ Y ∈ R, weightOn κ φ Y) = weightOn κ φ (U R) :=
    (show (∏ l ∈ U R, regBlock κ φ l) = ∏ Y ∈ R, ∏ l ∈ Y, regBlock κ φ l from prod_biUnion hr).symm
  simp only [prod_mul_distrib,prod_const,he,← mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Coupling.cost_le (add_nonneg ha
    (mul_nonneg (Nat.cast_nonneg _) (crossCost_nn ..))) hc) (weightOn_nn hk _ _)

def pieces (L : ℕ) (Λ : Finset Blk) (S : Sets) (Z : Finset Blk) : Finset ClusterSet :=
  let c : Finset Blk ⊕ Finset Blk → Finset Blk := Sum.elim id id
  (((polys Λ).disjSum S).powerset.filter (Cluster.Conn (tch (Tch L) c))).filter
    (fun R => supp c R = Z)

def termAt (L : ℕ) (S : Sets) (A : Table Z) (R : ClusterSet) (x : Space Z) :=
  term (Tch L) (A.w x) (A.K x) (A.f x) (A.fi x) S R

def pieceCost (n m : ℕ) (a b : ℝ) := 2 * (crossCost m n b * leftCost n m a b)

lemma pieceCost_nn (n m : ℕ) (a b : ℝ) : 0 ≤ pieceCost n m a b :=
  mul_nonneg zero_le_two (mul_nonneg (crossCost_nn ..) (zero_le_one.trans (times_one ..)))

lemma weightOn_sdiff (φ : Space Z) (κ : ℝ) (hy : Y ⊆ Z) :
    weightOn κ φ (Z \ Y) * weightOn κ φ Y = largeReg κ φ :=
  (prod_sdiff hy (f := fun l => regBlock κ φ l)).trans (reg_restrict κ φ (Subset.refl Z)).symm

theorem piece_pair (hL : 0 < L) (H : StablePairs h d b κ φ S A B) (G : SourcePairs h d a κ φ A B)
    (hh : 0 ≤ h) (hd : 0 ≤ d) (hb : 0 ≤ b) (ha : 0 ≤ a) (hk : 0 ≤ κ) (hn : Z.card ≤ n)
    (hm : S.card ≤ m) {R : ClusterSet} (hr : R ∈ pieces L Λ S Z) :
    JetPair h d (pieceCost n m a b * largeReg κ φ) φ (termAt L S A R) (termAt L S B R) := by
  by_cases hv : Valid (Tch L) R
  swap
  · have e (A : Table Z) : termAt L S A R = fun _ => 0 := by funext x; simp [termAt,term,hv]
    rw [e,e]; exact JetPair.zero (mul_nonneg (pieceCost_nn ..) (Real.exp_pos _).le) hd _
  have hz : supp (Sum.elim id id) R = Z := (mem_filter.mp hr).2
  have hs : R.toRight ⊆ S := fun W hw => inr_mem_disjSum.mp
    (mem_powerset.mp (mem_filter.mp (mem_filter.mp hr).1).1 (mem_toRight.mp hw))
  have hu : U R.toLeft ⊆ Z := by
    intro x hx
    obtain ⟨Y,hy,hx⟩ := mem_U.mp hx
    rw [← hz]; exact mem_biUnion.mpr ⟨_,mem_toLeft.mp hy,hx⟩
  have hw (W) (hW : W ∈ R.toRight) : W \ U R.toLeft ⊆ Z \ U R.toLeft := by
    intro x hx
    rw [← hz]
    exact Finset.mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨_,mem_toRight.mp hW,(Finset.mem_sdiff.mp hx).1⟩,(Finset.mem_sdiff.mp hx).2⟩
  have hl : (↑R.toLeft : Set (Finset Blk)).PairwiseDisjoint id :=
    fun X hx Y hy hne => apart_disjoint (tch_refl hL) (hv.1 X hx Y hy hne)
  have eq (A : Table Z) : termAt L S A R = fun x =>
      crossing (newBlock A S) A.fi (Z \ U R.toLeft) (U R.toLeft) R.toRight x *
        (∏ Y ∈ R.toLeft, Ktilde L S A Y x) := by
    funext x
    rw [termAt,term,if_pos hv,hz,mul_right_comm]
    rfl
  have h₁ := H.cross hh hd hb hk hn hm Finset.sdiff_subset (disjoint_left.mpr fun _ hu hv => (Finset.mem_sdiff.mp hu).2 hv) hs hw
  have h₂ := kt_product L H G hh hd hb ha hk hn hm hu hl
  have ht := h₁.mul h₂ hh hd
  rw [mul_mul_mul_comm (crossCost ..),weightOn_sdiff φ κ hu,← mul_assoc (2:ℝ)] at ht
  rw [eq,eq]
  exact ht

def nbCount (n : ℕ) := n * (2*14+1)^3
def smCount (n : ℕ) := 2^(nbCount n)
def extCount (n : ℕ) := 2^(smCount n + smCount n)
def extCost (n : ℕ) (a b : ℝ) := (extCount n : ℝ) * pieceCost n (smCount n) a b

lemma polys_count (hn : Z.card ≤ n) : (polys (nb Z)).card ≤ smCount n := by
  refine (card_filter_le _ _).trans ?_
  rw [card_powerset]
  refine Nat.pow_le_pow_right (by decide) (le_trans ?_ (Nat.mul_le_mul_right ((2*14+1)^3) hn))
  exact card_biUnion_le_card_mul _ _ _ fun l _ => card_image_le.trans (card_box _ _).le

lemma sm_count (L : ℕ) (hn : Z.card ≤ n) : (SmA L (nb Z)).card ≤ smCount n := by
  apply le_trans _ (polys_count hn)
  refine card_le_card fun W hw => ?_
  obtain ⟨h₁,h₂,_⟩ := mem_SmA.mp hw
  exact mem_polys.mpr ⟨h₁,h₂.1⟩

def full (L : ℕ) (A : Table Z) (x : Space Z) :=
  extr (Tch L) (nb Z) (A.w x) (A.K x) (A.f x) (A.fi x) (SmA L (nb Z)) Z

theorem full_pair (hL : 0 < L) (H : StablePairs h d b κ φ (SmA L (nb Z)) A B)
    (G : SourcePairs h d a κ φ A B) (hh : 0 ≤ h) (hd : 0 ≤ d) (hb : 0 ≤ b)
    (ha : 0 ≤ a) (hk : 0 ≤ κ) (hn : Z.card ≤ n) :
    JetPair h d (extCost n a b * largeReg κ φ) φ (full L A) (full L B) := by
  let S := SmA L (nb Z)
  have hc : (pieces L (nb Z) S Z).card ≤ extCount n := by
    refine (card_filter_le _ _).trans ((card_filter_le _ _).trans ?_)
    rw [card_powerset,card_disjSum]
    exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add (polys_count hn) (sm_count L hn))
  rw [extCost,mul_assoc]
  exact JetPair.sum_const _ hc (mul_nonneg (pieceCost_nn ..) (Real.exp_pos _).le) hd
    (F := termAt L S A) (G := termAt L S B)
    (fun _ hr => piece_pair hL H G hh hd hb ha hk hn (sm_count L hn) hr)

end
end ConformalPhi4.Flow.FC.UV.Bulk
