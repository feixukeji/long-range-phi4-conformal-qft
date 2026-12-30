import ConformalPhi4.Volume.Small
import ConformalPhi4.PairNew

/-! The rooted tree sum on the quotient graph. -/
open Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Tiling BMS Cluster Polymer ActBound Extraction Classical

attribute [local irreducible] Dg
private lemma count_base {a L : ℕ} [NeZero a] (ha : 9 ≤ a) (hL : 1 ≤ L) (i : Site a) :
    (((small a).filter (fun W => i ∈ W)).card : ℝ) ≤ Dg L := by
  let l := block 1 (rep i)
  have hp := project_small ha hL l
  rw [show residue a l = i from reduce_rep i] at hp
  have hh : ((small a).filter (fun W => i ∈ W)).card ≤ Dg L := by
    rw [← hp]
    exact (card_image_le (s := sm L l) (f := project a)).trans (card_sm hL l)
  exact_mod_cast hh

local instance (priority := high) rootEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

variable {a L : ℕ} [NeZero a] {b m : ℝ}

def rootSum (b : ℝ) (k : Pol a ℝ) (x : Site a) :=
  ∑ X ∈ univ.powerset.filter (fun X => x ∈ X), b ^ X.card * k X

structure RootBound (b : ℝ) (k : Pol a ℝ) (m : ℝ) : Prop where
  nonneg : ∀ X, 0 ≤ k X
  bound : ∀ x, rootSum b k x ≤ m

def incident {ι : Type} (S : Finset ι) (s : ι → Finset (Site a))
    (b : ℝ) (w : ι → ℝ) (x : Site a) :=
  ∑ i ∈ S.filter (fun i => x ∈ s i), b ^ (s i).card * w i

lemma RootBound.incident {k : Pol a ℝ} (h : RootBound b k m) (hb : 0 ≤ b) (x : Site a) :
    Volume.incident (polys univ) id b k x ≤ m := by
  refine le_trans ?_ (h.bound x)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset _ _))
    (fun Y _ _ => mul_nonneg (pow_nonneg hb _) (h.nonneg _))

lemma RootBound.add {k l : Pol a ℝ} {n : ℝ} (hk : RootBound b k m) (hl : RootBound b l n) :
    RootBound b (k+l) (m+n) := by
  refine ⟨fun X => add_nonneg (hk.nonneg X) (hl.nonneg X),fun x => ?_⟩
  simp only [rootSum,Pi.add_apply,mul_add,sum_add_distrib]
  exact add_le_add (hk.bound x) (hl.bound x)

lemma RootBound.weaken {t : ℝ} {k : Pol a ℝ} (hk : RootBound b k m) (ht : 0 ≤ t) (hle : t ≤ b) :
    RootBound t k m := by
  refine ⟨hk.nonneg, fun x => le_trans ?_ (hk.bound x)⟩
  exact sum_le_sum fun Y _ => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hle _) (hk.nonneg Y)

lemma RootBound.factor {t : ℝ} {k : Pol a ℝ} (ht : 0 ≤ t) (h : RootBound (b*t) k m) :
    RootBound b (fun X => t^X.card * k X) m := by
  refine ⟨fun X => mul_nonneg (pow_nonneg ht _) (h.nonneg X),fun x => ?_⟩
  simpa only [rootSum,mul_pow,mul_assoc] using h.bound x

theorem tree_sum {ι : Type} [DecidableEq ι] {s : ι → Finset (Site a)} {S : Finset ι}
    {w : ι → ℝ} (V : Finset ι → Prop) (hb : 1 ≤ b) (hw : ∀ i, 0 ≤ w i) (hm : 0 ≤ m)
    (hs : ∀ x, incident S s (b * Real.exp 1) w x ≤ m) (ht : 27*m ≤ 1) :
    RootBound b (nact Adj s S V w) m := by
  have he (x : Site a) :
      (∑ i ∈ S.filter (fun i => x ∈ s i), gw (fun _ => b) (s i) * w i *
        Real.exp ((s i \ ∅).card)) ≤ m := by
    unfold gw
    simp only [prod_const,sdiff_empty]
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) (hs x)
    rw [mul_pow,← Real.exp_nat_mul,mul_one,mul_right_comm]
  refine ⟨nact_nonneg hw,fun x => ?_⟩
  have h := sum_gw_nact_le (Λ := univ) (Fz := ∅) (T := Adj) (s := s)
    (S := S) (V := V) (γ := fun _ => b) (fun _ _ => adj_symm) (fun _ _ => subset_univ _)
    (fun _ _ _ i _ j _ hn hij => by
      unfold link
      simp only [sdiff_empty]
      unfold tch Apart at hij
      push Not at hij
      exact hij.resolve_left hn)
    (fun _ => hb) hw hm (by norm_num : (0:ℝ) ≤ 27) (fun i _ => he i)
    (fun i _ => by exact_mod_cast degree (univ \ (∅ : Finset (Site a))) i) ht x
  have hu := h.trans (he x)
  simp only [gw,prod_const] at hu
  unfold rootSum
  convert! hu using 1

lemma small_count (ha : 9 ≤ a) (hL : 1 ≤ L) (i : Site a) :
    (((small a).filter (fun W => i ∈ W)).card : ℝ) ≤ Dg L := by
  have h := count_base ha hL i
  convert! h using 1
  congr!

lemma small_incident (ha : 9 ≤ a) (hL : 1 ≤ L) (hb : 1 ≤ b) {r : ℝ} (hr : 0 ≤ r)
    (i : Site a) : incident (small a) id b (fun _ => r) i ≤ (Dg L:ℝ) * (b^8*r) := by
  have hc := small_count ha hL i
  unfold incident
  refine (sum_le_sum (fun W hw => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb
    (mem_filter.mp (mem_filter.mp hw).1).2.2) hr)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (mul_nonneg (pow_nonneg (zero_le_one.trans hb) _) hr)

lemma fibre_count [NeZero L] (ho : Odd L) (i : Site a) :
    (((univ : Finset (Site (a*L))).filter (fun x => parent a L x = i)).card : ℝ) ≤ Dg L := by
  have hi : Lift {i} rep := by
    refine ⟨fun _ _ => reduce_rep _,?_⟩
    intro x hx y hy _
    rw [mem_singleton.mp hx,mem_singleton.mp hy]
    exact ConformalPhi4.Lattice.touch_refl _
  have he := children_kids ho hi
  simp only [children,mem_singleton,image_singleton,Function.comp_apply] at he
  have h := card_kids_le (L := L) {block 1 (rep i)}
  have hin : Function.Injective (block 0 ∘ childLift L (rep (a := a))) := lower_inj reduce_rep
  rw [card_singleton,one_mul,← he,card_image_of_injective _ hin] at h
  have h' : (2*L+1)^3 ≤ Dg L := by unfold Dg; exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (Nat.le_add_right _ _)
  exact_mod_cast h.trans h'

end
end ConformalPhi4.Volume
