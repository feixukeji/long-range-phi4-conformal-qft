import ConformalPhi4.Volume.Contact
import ConformalPhi4.Volume.MarkNorm
import ConformalPhi4.InsUnit

/-! Absolute sums of contact families at fixed weight on a quotient.
Only the 27-neighbour bound enters. -/
open Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Cluster Polymer Extraction Ins Classical

local instance (priority := high) capSiteEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _
variable {a : ℕ} [NeZero a] {B X : Finset (Site a)} {k : Pol a ℝ} {β b : ℝ}

def unitCap (k : Pol a ℝ) (B X : Finset (Site a)) :=
  ∑ C ∈ (fat Adj X B).filter (fun C => B ∪ U C = X), (2:ℝ)^B.card * ∏ Y ∈ C, k Y

def unitPrice (b β : ℝ) (n : ℕ) := b^n * 2^n * Real.exp (n * (27 * β))

lemma fat_info {ι : Type} {T : ι → ι → Prop} {S D : Finset ι} {C : Finset (Finset ι)}
    (hc : C ∈ fat T S D) : C ∈ fams T S ∧ ∀ Y ∈ C, ¬ Apart T D Y := mem_filter.mp hc

omit [NeZero a] in
lemma unitCap_nonneg (hk : ∀ X, 0 ≤ k X) (B X : Finset (Site a)) : 0 ≤ unitCap k B X :=
  sum_nonneg fun _ _ => mul_nonneg (by positivity) (prod_nonneg fun _ _ => hk _)

lemma near_sum (hb : 1 ≤ b) (hn : RootBound b k β) (hβ : 0 ≤ β) (B : Finset (Site a)) :
    ∑ Y ∈ (univ : Finset (Site a)).powerset.filter (fun Y => ¬ Apart Adj B Y),
      b^Y.card * k Y ≤ B.card * (27 * β) := by
  have hk := hn.nonneg
  let g := fun Y : Finset (Site a) => b^Y.card * k Y
  have hg (Y) : 0 ≤ g Y := mul_nonneg (by have := zero_le_one.trans hb; positivity) (hk _)
  let s := fun x => (univ : Finset (Site a)).powerset.filter fun Y => x ∈ Y
  have hp (x) (_ : x ∈ (univ : Finset (Site a))) : ∑ Y ∈ s x, g Y ≤ β := hn.bound x
  let t := fun z => ((univ : Finset (Site a)).filter (Adj z)).biUnion s
  have hsub : (univ : Finset (Site a)).powerset.filter (fun Y => ¬ Apart Adj B Y) ⊆ B.biUnion t := by
    intro Y hy
    obtain ⟨he,ha⟩ := mem_filter.mp hy
    unfold Apart at ha
    push Not at ha
    obtain ⟨z,hz,x,hx,hzx⟩ := ha
    exact mem_biUnion.mpr ⟨z,hz,mem_biUnion.mpr ⟨x,
      mem_filter.mpr ⟨mem_powerset.mp he hx,hzx⟩,mem_filter.mpr ⟨he,hx⟩⟩⟩
  have ht (z) (_ : z ∈ B) : ∑ Y ∈ t z, g Y ≤ 27 * β := by
    refine (sum_biUnion_le' hg _ _).trans ((sum_le_sum
      fun x hx => hp x (mem_filter.mp hx).1).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast degree univ z) hβ
  refine (sum_le_sum_of_subset_of_nonneg hsub fun Y _ _ => hg Y).trans ?_
  exact (sum_biUnion_le' hg _ _).trans ((sum_le_sum ht).trans_eq (by rw [sum_const,nsmul_eq_mul]))


theorem unit_total (hb : 1 ≤ b) (hn : RootBound b k β) (hβ : 0 ≤ β)
    (B : Finset (Site a)) (S : Finset (Finset (Site a))) :
    ∑ X ∈ S, b^X.card * unitCap k B X ≤ unitPrice b β B.card := by
  have hk := hn.nonneg
  let T := (univ : Finset (Site a)).powerset.filter fun Y => ¬ Apart (Adj) B Y
  let w := b
  let g := fun Y : Finset (Site a) => w^Y.card * k Y
  have hw := hb
  have hg (Y) : 0 ≤ g Y := mul_nonneg (pow_nonneg (zero_le_one.trans hw) _) (hk _)
  have hprod : ∑ a ∈ T.powerset, ∏ Y ∈ a, g Y ≤ Real.exp (B.card * (27 * β)) := by
    rw [← prod_one_add]
    refine le_trans ?_ (Real.exp_le_exp.mpr (near_sum hb hn hβ B))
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
    obtain ⟨_,ht⟩ := fat_info (mem_filter.mp hf).1
    exact mem_powerset.mpr fun Y hY => mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),ht _ hY⟩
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


end
end ConformalPhi4.Volume
