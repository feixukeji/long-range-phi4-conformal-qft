import ConformalPhi4.UV.Coupling.Blocked

/-! B10。展开每个交叉乘积，将所有逆指数和同一块上的正指数相消。
每项只需比较单块的稳定权，场范数中不出现孤立的正指数。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Bulk
open BMS Tiling Classical Extraction Polymer Coupling
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
set_option Elab.async false

abbrev Sets := Finset (Finset Blk)

structure Table (Z : Finset Blk) where
  w : Space Z → Blk → ℂ
  f : Space Z → Finset Blk → Blk → ℂ
  fi : Space Z → Finset Blk → Blk → ℂ
  inv : ∀ x W l, f x W l * fi x W l = 1
  K : Space Z → Finset Blk → ℂ

variable {Z Y U₀ : Finset Blk} {A B : Table Z} {S T : Sets} {n m : ℕ}
    {h d b κ : ℝ} {φ : Space Z}

def weightOn (κ : ℝ) (φ : Space Z) (Y : Finset Blk) := ∏ l ∈ Y, regBlock κ φ l

lemma weightOn_nn (hk : 0 ≤ κ) (φ : Space Z) (Y : Finset Blk) : 0 ≤ weightOn κ φ Y :=
  prod_nonneg fun _ _ => zero_le_one.trans (regBlock_one hk φ _)

def StablePairs (h d b κ : ℝ) (φ : Space Z) (S : Sets) (A B : Table Z) :=
  ∀ T ⊆ S, ∀ l ∈ Z, JetPair h d (b * regBlock κ φ l) φ
    (fun x => newW (A.w x) (A.f x) T l) (fun x => newW (B.w x) (B.f x) T l)

lemma StablePairs.wt (H : StablePairs h d b κ φ S A B) (hh : 0 ≤ h) (hd : 0 ≤ d)
    (hb : 0 ≤ b) (hk : 0 ≤ κ) (hn : Z.card ≤ n) (hy : Y ⊆ Z) (ht : T ⊆ S) :
    JetPair h d (times n b * weightOn κ φ Y) φ
      (fun x => Extraction.wt (newW (A.w x) (A.f x) T) Y)
      (fun x => Extraction.wt (newW (B.w x) (B.f x) T) Y) := by
  refine (JetPair.prod Y hh hd (B := fun l => b * regBlock κ φ l)
    (F := fun l x => newW (A.w x) (A.f x) T l)
    (G := fun l x => newW (B.w x) (B.f x) T l)
    (fun l hl => H T ht l (hy hl))).mono hd ?_
  simp only [prod_mul_distrib,prod_const,← mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Coupling.cost_le hb ((card_le_card hy).trans hn)) (weightOn_nn hk _ _)

lemma swap_wt (a : Blk → ℂ) (f : Finset Blk → Blk → ℂ)
    (hu : Disjoint Y U₀) (ht : ∀ W ∈ T, W \ U₀ ⊆ Y) :
    Extraction.wt a Y * (∏ W ∈ T, Extraction.wt (f W) (W \ U₀)) = Extraction.wt (newW a f T) Y := by
  simp only [Extraction.wt,newW,prod_mul_distrib]
  congr 1
  symm
  refine prod_comm' fun l W => ?_
  simp only [mem_filter,Finset.mem_sdiff]
  constructor
  · rintro ⟨hl,hw,hm⟩
    exact ⟨⟨hm,disjoint_left.mp hu hl⟩,hw⟩
  · rintro ⟨⟨hl,hm⟩,hw⟩
    exact ⟨ht W hw (Finset.mem_sdiff.mpr ⟨hl,hm⟩),hw,hl⟩

lemma remove_new (A : Table Z) (x : Space Z) (ht : T ⊆ S) :
    newW (newW (A.w x) (A.f x) S) (A.fi x) T = newW (A.w x) (A.f x) (S \ T) := by
  funext l
  let p := fun W : Finset Blk => l ∈ W
  have hs := filter_subset_filter p ht
  have he : (S \ T).filter p = (S.filter p) \ T.filter p := by
    ext W; simp only [mem_filter,Finset.mem_sdiff]; tauto
  have hh : (∏ W ∈ T.filter p, A.f x W l) * (∏ W ∈ T.filter p, A.fi x W l) = 1 := by
    rw [← prod_mul_distrib]; exact prod_eq_one fun W _ => A.inv x W l
  unfold newW
  rw [he,← prod_sdiff hs (f := fun W => A.f x W l),mul_assoc,mul_assoc,hh,mul_one]

def crossing (a : Space Z → Blk → ℂ) (f : Space Z → Finset Blk → Blk → ℂ)
    (Y U₀ : Finset Blk) (T : Sets) (x : Space Z) :=
  Extraction.wt (a x) Y * ∏ W ∈ T, (Extraction.wt (f x W) (W \ U₀) - 1)

lemma crossing_eq (a : Space Z → Blk → ℂ) (f : Space Z → Finset Blk → Blk → ℂ)
    (hu : Disjoint Y U₀) (ht : ∀ W ∈ T, W \ U₀ ⊆ Y) :
    crossing a f Y U₀ T = fun x => ∑ D ∈ T.powerset,
      (-1:ℂ)^D.card * Extraction.wt (newW (a x) (f x) (T \ D)) Y := by
  funext x
  rw [crossing,prod_sub (fun W => Extraction.wt (f x W) (W \ U₀)) (fun _ => 1),mul_sum]
  refine sum_congr rfl fun D _ => ?_
  rw [prod_const_one,mul_one,mul_left_comm,swap_wt _ _ hu
    (fun W hw => ht W (Finset.mem_sdiff.mp hw).1)]

def crossCost (m n : ℕ) (b : ℝ) := (↑(2^m:ℕ):ℝ) * (2 * times n b)
lemma crossCost_nn (m n : ℕ) (b : ℝ) : 0 ≤ crossCost m n b :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg zero_le_two (zero_le_one.trans (times_one ..)))

lemma cross_pair {a a' : Space Z → Blk → ℂ} {f f' : Space Z → Finset Blk → Blk → ℂ}
    (hh : 0 ≤ h) (hd : 0 ≤ d) (hk : 0 ≤ κ) (hm : T.card ≤ m)
    (hu : Disjoint Y U₀) (ht : ∀ W ∈ T, W \ U₀ ⊆ Y)
    (H : ∀ D ⊆ T, JetPair h d (times n b * weightOn κ φ Y) φ
      (fun x => Extraction.wt (newW (a x) (f x) D) Y) (fun x => Extraction.wt (newW (a' x) (f' x) D) Y)) :
    JetPair h d (crossCost m n b * weightOn κ φ Y) φ
      (crossing a f Y U₀ T) (crossing a' f' Y U₀ T) := by
  have hc : T.powerset.card ≤ 2^m := by rw [card_powerset]; exact Nat.pow_le_pow_right (by decide) hm
  have hp := zero_le_one.trans (times_one n b)
  have hw := weightOn_nn hk φ Y
  rw [crossing_eq _ _ hu ht,crossing_eq _ _ hu ht,crossCost,mul_assoc,mul_assoc]
  refine JetPair.sum_const T.powerset hc (by positivity) hd
    (F := fun D x => (-1:ℂ)^D.card * Extraction.wt (newW (a x) (f x) (T \ D)) Y)
    (G := fun D x => (-1:ℂ)^D.card * Extraction.wt (newW (a' x) (f' x) (T \ D)) Y) ?_
  intro D _
  have hs := (JetPair.const h d φ ((-1:ℂ)^D.card)).mul (H (T \ D) Finset.sdiff_subset) hh hd
  simpa only [norm_pow,norm_neg,norm_one,one_pow,one_mul] using hs

def newBlock (A : Table Z) (S : Sets) (x : Space Z) := newW (A.w x) (A.f x) S

theorem StablePairs.cross (H : StablePairs h d b κ φ S A B)
    (hh : 0 ≤ h) (hd : 0 ≤ d) (hb : 0 ≤ b) (hk : 0 ≤ κ) (hn : Z.card ≤ n)
    (hm : S.card ≤ m) (hy : Y ⊆ Z) (hu : Disjoint Y U₀) (ht : T ⊆ S)
    (hw : ∀ W ∈ T, W \ U₀ ⊆ Y) :
    JetPair h d (crossCost m n b * weightOn κ φ Y) φ
      (crossing (newBlock A S) A.fi Y U₀ T) (crossing (newBlock B S) B.fi Y U₀ T) := by
  refine cross_pair hh hd hk ((card_le_card ht).trans hm) hu hw fun D hD => ?_
  simp only [newBlock,remove_new _ _ (hD.trans ht)]
  exact H.wt hh hd hb hk hn hy Finset.sdiff_subset

def jCost (m n : ℕ) (b : ℝ) := (↑(2^m:ℕ):ℝ) * crossCost m n b

theorem StablePairs.j {L : ℕ} (H : StablePairs h d b κ φ S A B)
    (hh : 0 ≤ h) (hd : 0 ≤ d) (hb : 0 ≤ b) (hk : 0 ≤ κ) (hn : Z.card ≤ n)
    (hm : S.card ≤ m) (hy : Y ⊆ Z) :
    JetPair h d (jCost m n b * weightOn κ φ Y) φ
      (fun x => Extraction.wt (A.w x) Y * Jp (Tch L) (A.f x) S Y)
      (fun x => Extraction.wt (B.w x) Y * Jp (Tch L) (B.f x) S Y) := by
  let M := (S.powerset.filter (Cluster.Conn (tch (Tch L) id))).filter (fun T => supp id T = Y)
  have hc : M.card ≤ 2^m := by
    refine (card_filter_le _ _).trans ((card_filter_le _ _).trans ?_)
    rw [card_powerset]; exact Nat.pow_le_pow_right (by decide) hm
  have he (A : Table Z) : (fun x => Extraction.wt (A.w x) Y * Jp (Tch L) (A.f x) S Y) =
      fun x => ∑ T ∈ M, crossing A.w A.f Y ∅ T x := by
    funext x; simp only [Jp,Extraction.act,crossing,sdiff_empty,mul_sum,M]
  rw [he,he,jCost,mul_assoc]
  refine JetPair.sum_const M hc (mul_nonneg (crossCost_nn ..) (weightOn_nn hk _ _)) hd
    (F := fun T => crossing A.w A.f Y ∅ T) (G := fun T => crossing B.w B.f Y ∅ T) ?_
  intro T hT
  have hs : T ⊆ S := mem_powerset.mp (mem_filter.mp (mem_filter.mp hT).1).1
  have hz : supp id T = Y := (mem_filter.mp hT).2
  refine cross_pair hh hd hk ((card_le_card hs).trans hm) (disjoint_empty_right _) ?_
    (fun D hD => H.wt hh hd hb hk hn hy (hD.trans hs))
  intro W hw l hl
  rw [← hz]
  exact mem_biUnion.mpr ⟨W,hw,(Finset.mem_sdiff.mp hl).1⟩


end
end ConformalPhi4.Flow.FC.UV.Bulk
