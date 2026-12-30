import ConformalPhi4.Volume.UnitCap

/-! The anchor of the inserted activity pays for the sum over Y.
All additional components touch B. -/
open Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Cluster Polymer Extraction Ins Classical

local instance (priority := high) joinSiteEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _
variable {a : ℕ} [NeZero a] {B X : Finset (Site a)} {k : Pol a ℝ} {β b : ℝ} {x : Site a} {w : Pol a ℝ} {c : ℝ}

def joinCap (k w : Pol a ℝ) (x : Site a) (B X : Finset (Site a)) :=
  ∑ Y ∈ X.powerset.filter (fun Y => x ∈ Y), w Y * unitCap k (B \ Y) (X \ Y)

omit [NeZero a] in
lemma joinCap_nonneg (hk : ∀ X, 0 ≤ k X) (hw : ∀ X, 0 ≤ w X) (B X : Finset (Site a)) :
    0 ≤ joinCap k w x B X :=
  sum_nonneg fun _ _ => mul_nonneg (hw _) (unitCap_nonneg hk _ _)

theorem join_total (hb : 1 ≤ b) (hn : RootBound b k β) (hβ : 0 ≤ β)
    (hw : RootBound b w c) (x : Site a) (B : Finset (Site a)) (S : Finset (Finset (Site a))) :
    ∑ X ∈ S, b^X.card * joinCap k w x B X ≤ c * unitPrice b β B.card := by
  let D := (univ : Finset (Site a)).powerset.filter (fun Y => x ∈ Y)
  have hp := zero_le_one.trans hb
  have ht (Y : Finset (Site a)) := (unit_total hb hn hβ (B \ Y) univ).trans
    (price_mono hb hβ (card_le_card sdiff_subset))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hw.bound x)
    (by unfold unitPrice; positivity : 0 ≤ unitPrice b β B.card))
  rw [rootSum,sum_mul]
  refine le_trans ?_ (sum_le_sum fun Y _ => mul_le_mul_of_nonneg_left (ht Y)
    (mul_nonneg (pow_nonneg hp _) (hw.nonneg Y)))
  unfold joinCap
  simp_rw [mul_sum]
  rw [sum_sigma',sum_sigma']
  refine sum_le_of_injOn (fun p => ⟨p.2,p.1 \ p.2⟩) (fun p _ =>
    mul_nonneg (mul_nonneg (pow_nonneg hp _) (hw.nonneg _))
      (mul_nonneg (pow_nonneg hp _) (unitCap_nonneg hn.nonneg _ _))) ?_ ?_ ?_
  · intro p h
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
      (mem_filter.mp (mem_sigma.mp h).2).2⟩,mem_univ _⟩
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
end ConformalPhi4.Volume
