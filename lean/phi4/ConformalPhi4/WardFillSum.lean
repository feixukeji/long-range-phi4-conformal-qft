import ConformalPhi4.WardFillIdentity

/-! Absolute sums on arbitrary finite subsets of layer zero. This uses
the counting argument of Volume.UnitCap and Volume.JoinCap with a
finite envelope in place of the quotient. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.BMS.Fill
noncomputable section
open Flow Flow.FC Tiling Extraction Reblock Step Polymer Cluster Ins Classical
set_option maxHeartbeats 1100000
open ActBound
structure RootBound (Λ : Finset Blk) (b : ℝ) (k : Finset Blk → ℝ) (β : ℝ) : Prop where
  nonneg : ∀ X, 0 ≤ k X
  bound : ∀ x ∈ Λ, ∑ Y ∈ Λ.powerset.filter (fun Y => x ∈ Y), b^Y.card * k Y ≤ β

variable {L : ℕ} {Λ : Finset Blk} (ho : Odd L) (hΛ : ∀ x ∈ Λ, x.lev = 0)
    {B X : Finset Blk} {k w : Finset Blk → ℝ} {β b c : ℝ} {x : Blk}

def unitCap (L : ℕ) (k : Finset Blk → ℝ) (B X : Finset Blk) :=
  ∑ C ∈ (fat (Tch L) X B).filter (fun C => B ∪ U C = X), (2:ℝ)^B.card * ∏ Y ∈ C, k Y

def unitPrice (b β : ℝ) (n : ℕ) := b^n * 2^n * Real.exp (n * (27 * β))

lemma fat_info {ι : Type} {T : ι → ι → Prop} {S D : Finset ι} {C : Finset (Finset ι)}
    (hc : C ∈ fat T S D) : C ∈ fams T S ∧ ∀ Y ∈ C, ¬ Apart T D Y := mem_filter.mp hc

lemma unitCap_nonneg (hk : ∀ X, 0 ≤ k X) (B X : Finset Blk) : 0 ≤ unitCap L k B X :=
  sum_nonneg fun _ _ => mul_nonneg (by positivity) (prod_nonneg fun _ _ => hk _)

include ho hΛ in
lemma near_sum (hb : 1 ≤ b) (hn : RootBound Λ b k β) (hβ : 0 ≤ β) (B : Finset Blk) (hB : B ⊆ Λ) :
    ∑ Y ∈ Λ.powerset.filter (fun Y => ¬ Apart (Tch L) B Y),
      b^Y.card * k Y ≤ B.card * (27 * β) := by
  have hk := hn.nonneg
  let g := fun Y : Finset Blk => b^Y.card * k Y
  have hg (Y) : 0 ≤ g Y := mul_nonneg (by have := zero_le_one.trans hb; positivity) (hk _)
  let s := fun x => Λ.powerset.filter fun Y => x ∈ Y
  have hp (x) (hx : x ∈ Λ) : ∑ Y ∈ s x, g Y ≤ β := hn.bound x hx
  let t := fun z => (Λ.filter ((Tch L) z)).biUnion s
  have hsub : Λ.powerset.filter (fun Y => ¬ Apart (Tch L) B Y) ⊆ B.biUnion t := by
    intro Y hy
    obtain ⟨he,ha⟩ := mem_filter.mp hy
    unfold Apart at ha
    push Not at ha
    obtain ⟨z,hz,x,hx,hzx⟩ := ha
    exact mem_biUnion.mpr ⟨z,hz,mem_biUnion.mpr ⟨x,
      mem_filter.mpr ⟨mem_powerset.mp he hx,hzx⟩,mem_filter.mpr ⟨he,hx⟩⟩⟩
  have ht (z) (hz : z ∈ B) : ∑ Y ∈ t z, g Y ≤ 27 * β := by
    refine (sum_biUnion_le' hg _ _).trans ((sum_le_sum
      fun x hx => hp x (mem_filter.mp hx).1).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast uniform_degree ho.pos hΛ z (hB hz)) hβ
  refine (sum_le_sum_of_subset_of_nonneg hsub fun Y _ _ => hg Y).trans ?_
  exact (sum_biUnion_le' hg _ _).trans ((sum_le_sum ht).trans_eq (by rw [sum_const,nsmul_eq_mul]))


include ho hΛ in
theorem unit_total (hb : 1 ≤ b) (hn : RootBound Λ b k β) (hβ : 0 ≤ β)
    (B : Finset Blk) (hB : B ⊆ Λ) (S : Finset (Finset Blk)) (hS : ∀ X ∈ S, X ⊆ Λ) :
    ∑ X ∈ S, b^X.card * unitCap L k B X ≤ unitPrice b β B.card := by
  have hk := hn.nonneg
  let T := Λ.powerset.filter fun Y => ¬ Apart (Tch L) B Y
  let w := b
  let g := fun Y : Finset Blk => w^Y.card * k Y
  have hw := hb
  have hg (Y) : 0 ≤ g Y := mul_nonneg (pow_nonneg (zero_le_one.trans hw) _) (hk _)
  have hprod : ∑ a ∈ T.powerset, ∏ Y ∈ a, g Y ≤ Real.exp (B.card * (27 * β)) := by
    rw [← prod_one_add]
    refine le_trans ?_ (Real.exp_le_exp.mpr (near_sum ho hΛ hb hn hβ B hB))
    rw [Real.exp_sum]
    exact prod_le_prod (fun Y _ => add_nonneg zero_le_one (hg Y))
      (fun Y _ => by rw [add_comm]; exact Real.add_one_le_exp _)
  let C := w^B.card * 2^B.card
  have hc : 0 ≤ C := by unfold C w; have := zero_le_one.trans hb; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hprod hc)
  rw [mul_sum]
  unfold unitCap
  simp_rw [mul_sum]
  rw [sum_sigma']
  refine sum_le_of_injOn (fun p => p.2) (fun a _ =>
    mul_nonneg hc (prod_nonneg fun Y _ => hg Y)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨_,hf⟩ := mem_sigma.mp hp
    obtain ⟨ha,ht⟩ := fat_info (mem_filter.mp hf).1
    exact mem_powerset.mpr fun Y hY => mem_filter.mpr ⟨mem_powerset.mpr (((mem_fams.mp ha).1 Y hY).trans (hS p.1 (mem_sigma.mp hp).1)),ht _ hY⟩
  · rintro ⟨X,a⟩ hx ⟨Y,b⟩ hy he
    change a = b at he
    subst b
    have hx' : B ∪ U a = X := (mem_filter.mp (mem_sigma.mp hx).2).2
    have hy' : B ∪ U a = Y := (mem_filter.mp (mem_sigma.mp hy).2).2
    rw [← hx',← hy']
  · intro p hp
    have h : B ∪ U p.2 = p.1 := (mem_filter.mp (mem_sigma.mp hp).2).2
    have hcard : p.1.card ≤ B.card + ∑ Y ∈ p.2, Y.card := by
      rw [← h]
      exact (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
    have hpow : w^p.1.card ≤ w^B.card * ∏ Y ∈ p.2, w^Y.card := by
      rw [prod_pow_eq_pow_sum,← pow_add]
      exact pow_le_pow_right₀ hw hcard
    refine (mul_le_mul_of_nonneg_right hpow (mul_nonneg (by positivity)
      (prod_nonneg fun Y _ => hk Y))).trans_eq ?_
    dsimp only [C,g]
    rw [prod_mul_distrib]
    ring


lemma price_mono (hb : 1 ≤ b) (hβ : 0 ≤ β) {n m : ℕ} (h : n ≤ m) :
    unitPrice b β n ≤ unitPrice b β m := by
  have := zero_le_one.trans hb
  unfold unitPrice
  gcongr
  all_goals norm_num

def joinCap (L : ℕ) (k w : Finset Blk → ℝ) (x : Blk) (B X : Finset Blk) :=
  ∑ Y ∈ X.powerset.filter (fun Y => x ∈ Y), w Y * unitCap L k (B \ Y) (X \ Y)

lemma joinCap_nonneg (hk : ∀ X, 0 ≤ k X) (hw : ∀ X, 0 ≤ w X) (B X : Finset Blk) :
    0 ≤ joinCap L k w x B X :=
  sum_nonneg fun _ _ => mul_nonneg (hw _) (unitCap_nonneg hk _ _)

include ho hΛ in
theorem join_total (hb : 1 ≤ b) (hn : RootBound Λ b k β) (hβ : 0 ≤ β)
    (hw : RootBound Λ b w c) (x : Blk) (hx : x ∈ Λ) (B : Finset Blk) (hB : B ⊆ Λ) (S : Finset (Finset Blk)) (hS : ∀ X ∈ S, X ⊆ Λ) :
    ∑ X ∈ S, b^X.card * joinCap L k w x B X ≤ c * unitPrice b β B.card := by
  let D := Λ.powerset.filter (fun Y => x ∈ Y)
  have hp := zero_le_one.trans hb
  have ht (Y : Finset Blk) := (unit_total ho hΛ hb hn hβ (B \ Y) (sdiff_subset.trans hB) Λ.powerset (fun _ h => mem_powerset.mp h)).trans
    (price_mono hb hβ (card_le_card sdiff_subset))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hw.bound x hx)
    (by unfold unitPrice; positivity : 0 ≤ unitPrice b β B.card))
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum fun Y _ => mul_le_mul_of_nonneg_left (ht Y)
    (mul_nonneg (pow_nonneg hp _) (hw.nonneg Y)))
  unfold joinCap
  simp_rw [mul_sum]
  rw [sum_sigma',sum_sigma']
  refine sum_le_of_injOn (fun p => ⟨p.2,p.1 \ p.2⟩) (fun p _ =>
    mul_nonneg (mul_nonneg (pow_nonneg hp _) (hw.nonneg _))
      (mul_nonneg (pow_nonneg hp _) (unitCap_nonneg hn.nonneg _ _))) ?_ ?_ ?_
  · intro p h
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp (mem_filter.mp (mem_sigma.mp h).2).1).trans (hS _ (mem_sigma.mp h).1)),
      (mem_filter.mp (mem_sigma.mp h).2).2⟩,mem_powerset.mpr (sdiff_subset.trans (hS _ (mem_sigma.mp h).1))⟩
  · rintro ⟨X,Y⟩ h ⟨X',Y'⟩ h' he
    have hy := mem_powerset.mp (mem_filter.mp (mem_sigma.mp h).2).1
    have hy' := mem_powerset.mp (mem_filter.mp (mem_sigma.mp h').2).1
    have he' : Y = Y' := congrArg Sigma.fst he
    subst Y'
    have e : X \ Y = X' \ Y := by simpa using he
    rw [show X = X' from (union_sdiff_of_subset hy).symm.trans
      (by rw [e,union_sdiff_of_subset hy'])]
  intro p h
  have hy := mem_powerset.mp (mem_filter.mp (mem_sigma.mp h).2).1
  dsimp only
  have he : b^p.1.card = b^p.2.card * b^(p.1 \ p.2).card := by
    rw [← pow_add,card_sdiff_of_subset hy,Nat.add_sub_of_le (card_le_card hy)]
  rw [he]; exact le_of_eq (by ring)

end
end ConformalPhi4.BMS.Fill
