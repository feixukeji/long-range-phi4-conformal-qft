import ConformalPhi4.UV.Coupling.Compatible

/-! 先在所有子块组成的场空间上处理 B9 的整个有限和。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Coupling
open BMS Tiling Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

set_option Elab.async false
open Polymer Reblock Extraction
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
    {D : DCutoff} {O : Orbit P ε} {J : O.S.rg.Shell} {X : Finset Blk} {k n : ℕ}

variable {C d : ℝ} {Z : Finset Blk} {K H : Family}

def fineSize (L n : ℕ) := n * (2*L+1)^3
def regionSize (L n : ℕ) := fineSize L (n*(2*14+1)^3)
def groupCount (L n : ℕ) := 2^(2^(regionSize L n) + regionSize L n)

lemma kids_count {L : ℕ} (hn : Z.card ≤ n) : (kids L Z).card ≤ fineSize L n := by
  refine le_trans ?_ (Nat.mul_le_mul_right ((2*L+1)^3) hn)
  refine card_biUnion_le_card_mul _ _ _ fun l _ => ?_
  exact card_image_le.trans ((card_filter_le _ _).trans (card_box _ _).le)

lemma region_count {L : ℕ} (hn : Z.card ≤ n) : (kids L (nb Z)).card ≤ regionSize L n := by
  apply kids_count
  refine le_trans ?_ (Nat.mul_le_mul_right ((2*14+1)^3) hn)
  exact card_biUnion_le_card_mul _ _ _ fun l _ => card_image_le.trans (card_box _ _).le

def groups (L : ℕ) (Z : Finset Blk) : Finset Group :=
  let A := kids L (nb Z)
  let s := cl (up (L := L))
  (((polys A).disjSum A).powerset.filter (Cluster.Conn (tch (Tch L) s))).filter
    (fun S => supp s S = Z)

lemma group_count {L : ℕ} (hn : Z.card ≤ n) : (groups L Z).card ≤ groupCount L n := by
  unfold groups groupCount
  refine (card_filter_le _ _).trans ((card_filter_le _ _).trans ?_)
  rw [card_powerset,card_disjSum]
  refine Nat.pow_le_pow_right (by decide) (Nat.add_le_add ?_ (region_count hn))
  refine (card_filter_le _ _).trans ?_
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by decide) (region_count hn)

def unused (L : ℕ) (Z : Finset Blk) (S : Group) :=
  units (up (L := L)) (kids L (nb Z)) (supp (cl (up (L := L))) S) \ occ S

lemma inside {L : ℕ} (ho : Odd L) (hz : IsPoly L 1 Z) {S : Group} (hs : S ∈ groups L Z) :
    occ S ⊆ kids L Z ∧ unused L Z S ⊆ kids L Z := by
  have he : supp (cl (up (L := L))) S = Z := (mem_filter.mp hs).2
  constructor
  · intro x hx
    apply (mem_kids ho (i := 0) hz.2).mpr
    rw [← he]; exact mem_supp_cl hx
  intro x hx
  apply (mem_kids ho (i := 0) hz.2).mpr
  rw [← he]
  unfold unused units at hx
  have hm := (mem_filter.mp (mem_sdiff.mp hx).1).2
  exact hm

def termCost (O : Orbit P ε) (n : ℕ) (C : ℝ) :=
  2 * (jointCost n (productCost O n C) * times n cellPrice)

lemma termCost_nn (O : Orbit P ε) (n : ℕ) (C : ℝ) : 0 ≤ termCost O n C :=
  mul_nonneg zero_le_two (mul_nonneg (mul_nonneg (productCost_nn ..) (by positivity))
    (zero_le_one.trans (times_one ..)))

def oneGroup (O : Orbit P ε) (J : O.S.rg.Shell) (k : ℕ) (K : Family) (Z : Finset Blk)
    (S : Group) (φ : Space (kids P.L Z)) :=
  if Ok (Tch P.L) S then groupMean O J k K S φ *
    ∏ x ∈ unused P.L Z S, block O J k false x φ else 0

lemma defect_nn (O : Orbit P ε) (J : O.S.rg.Shell) (n k : ℕ) : 0 ≤ defectBound O J n k := by
  unfold defectBound; positivity

lemma Ready.one (h : Ready O J k C d K H) (hb : Higher O)
    (hj : ReferenceShell O D J) (hg : O.S.D.g = D.bump)
    (hk : k ≠ 0) (hz : IsPoly P.L 1 Z) (hn : (kids P.L Z).card ≤ n)
    {S : Group} (hs : S ∈ groups P.L Z) (φ : Space (kids P.L Z)) :
    JetPair O.S.rg.h (d + defectBound O J n k)
      (termCost O n C * largeReg (4*P.κ) φ) φ
      (oneGroup O (O.J k) k K Z S) (oneGroup O J k H Z S) := by
  have hr := add_nonneg h.pos (defect_nn O J n k)
  unfold oneGroup
  by_cases ho : Ok (Tch P.L) S
  swap
  · simp only [if_neg ho]
    exact JetPair.zero (mul_nonneg (termCost_nn ..) (Real.exp_pos _).le) hr _
  simp only [if_pos ho]
  obtain ⟨hu,hs'⟩ := inside P.odd hz hs
  have h₁ := h.mean hb hj hg hk (kids_level P.odd (i := 0) hz.2) hn hu ho φ
  have h₂ := JetPair.prod_const (unused P.L Z S) ((card_le_card hs').trans hn)
    (zero_le_two.trans cellPrice_pos) O.hpos.le hr
    (F := fun x => block O (O.J k) k false x) (G := fun x => block O J k false x)
    (fun _ hx => (block_pair h.cells (hs' hx) φ).relax (le_add_of_nonneg_right (defect_nn ..)))
  unfold termCost
  rw [mul_assoc (2:ℝ),mul_right_comm _ (times n _)]
  exact h₁.mul h₂ O.hpos.le hr

def fine (O : Orbit P ε) (J : O.S.rg.Shell) (k : ℕ) (K : Family) (Z : Finset Blk) :=
  onFine P.L J.M.P (fun _ => 1) (O.x k).g (O.x k).m (J.D.cov.C 0) (ctAt P.L ε J.D.cov) K Z

lemma fine_eq (O : Orbit P ε) (J : O.S.rg.Shell) (k : ℕ) (K : Family) (Z : Finset Blk) :
    fine O J k K Z = fun φ => ∑ S ∈ groups P.L Z, oneGroup O J k K Z S φ := by
  funext φ
  unfold fine onFine 𝒮 Extraction.act groups
  refine sum_congr rfl fun S _ => ?_
  simp only [oneGroup,wgt,Pi.mul_apply,Finset.prod_apply,Complex.ofReal_one,one_mul]
  rfl

def fineCost (O : Orbit P ε) (n : ℕ) (C : ℝ) :=
  (groupCount P.L n : ℝ) * termCost O (fineSize P.L n) C

lemma fineCost_nn (O : Orbit P ε) (n : ℕ) (C : ℝ) : 0 ≤ fineCost O n C :=
  mul_nonneg (Nat.cast_nonneg _) (termCost_nn ..)

theorem Ready.fine_pair (h : Ready O J k C d K H) (hb : Higher O)
    (hj : ReferenceShell O D J) (hg : O.S.D.g = D.bump)
    (hk : k ≠ 0) (hz : IsPoly P.L 1 Z) (hn : Z.card ≤ n) (φ : Space (kids P.L Z)) :
    JetPair O.S.rg.h (d + defectBound O J (fineSize P.L n) k)
      (fineCost O n C * largeReg (4*P.κ) φ) φ (fine O (O.J k) k K Z) (fine O J k H Z) := by
  rw [fine_eq,fine_eq,fineCost,mul_assoc]
  exact JetPair.sum_const _ (group_count hn)
    (mul_nonneg (termCost_nn ..) (Real.exp_pos _).le) (add_nonneg h.pos (defect_nn ..))
    (F := oneGroup O (O.J k) k K Z) (G := oneGroup O J k H Z)
    (fun _ hs => h.one hb hj hg hk hz (kids_count hn) hs φ)

end
end ConformalPhi4.Flow.FC.UV.Coupling
