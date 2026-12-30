import ConformalPhi4.Volume.RootBound

/-! The two successive rooted sums of the extraction. -/
open Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Tiling BMS Cluster Polymer ActBound Extraction Classical

attribute [local irreducible] Dg
local instance (priority := high) esumEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

variable {a L : ℕ} [NeZero a] {b r m : ℝ}

def jpCost (a : ℕ) [NeZero a] (r : ℝ) : Pol a ℝ :=
  nact Adj id (small a) (fun _ => True) (fun _ => r)

def exCost (r : ℝ) (k : Pol a ℝ) : Pol a ℝ :=
  fun X => 2^X.card * nact Adj (Sum.elim id id) ((polys univ).disjSum (small a))
    (Valid Adj) (Sum.elim (k + jpCost a r) (fun _ => r)) X

def smallCost (L : ℕ) (b r : ℝ) := (Dg L:ℝ) * (((b*2 * Real.exp 1)*Real.exp 1)^8 * r)

lemma one_exp : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one

lemma smallCost_nonneg (L : ℕ) (b : ℝ) (hr : 0 ≤ r) : 0 ≤ smallCost L b r := by
  unfold smallCost; positivity

theorem jp_sum (ha : 9 ≤ a) (hL : 1 ≤ L) (hb : 1 ≤ b) (hr : 0 ≤ r)
    (ht : 27 * smallCost L b r ≤ 1) :
    RootBound (b*2 * Real.exp 1) (jpCost a r) (smallCost L b r) := by
  have hg := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hb one_le_two) one_exp
  exact tree_sum _ hg (fun _ => hr) (smallCost_nonneg _ _ hr)
    (small_incident ha hL (one_le_mul_of_one_le_of_one_le hg one_exp) hr) ht

omit [NeZero a] in
lemma incident_sum {ι μ : Type} (S : Finset ι) (T : Finset μ) (s : ι → Finset (Site a))
    (t : μ → Finset (Site a)) (b : ℝ) (u : ι → ℝ) (v : μ → ℝ) (x : Site a) :
    incident (S.disjSum T) (Sum.elim s t) b (Sum.elim u v) x =
      incident S s b u x + incident T t b v x := by
  unfold incident
  rw [Step.sum_disjSum_filter]
  rfl

theorem extraction_sum (ha : 9 ≤ a) (hL : 1 ≤ L) (hb : 1 ≤ b) (hr : 0 ≤ r)
    {k : Pol a ℝ} (hm : 0 ≤ m) (hk : RootBound (b*2*Real.exp 1) k m)
    (ht : 27 * (m + 2 * smallCost L b r) ≤ 1) :
    RootBound b (exCost r k) (m + 2 * smallCost L b r) := by
  have h₀ := smallCost_nonneg L b hr
  have h₁ := one_le_mul_of_one_le_of_one_le hb (one_le_two (α := ℝ))
  have hg := one_le_mul_of_one_le_of_one_le h₁ one_exp
  have hj := jp_sum ha hL hb hr (by linarith)
  have hc := hk.add hj
  refine RootBound.factor zero_le_two (tree_sum _ h₁ ?_ (by positivity) ?_ ht)
  · rintro (Y|W)
    · exact hc.nonneg Y
    exact hr
  intro x
  rw [incident_sum]
  have hs := (small_incident ha hL hg hr x).trans
    (show _ ≤ smallCost L b r from mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hg)
        (le_mul_of_one_le_right (zero_le_one.trans hg) one_exp) _) hr) (Nat.cast_nonneg _))
  exact (add_le_add (hc.incident (zero_le_one.trans hg) x) hs).trans_eq (by ring)

end
end ConformalPhi4.Volume
