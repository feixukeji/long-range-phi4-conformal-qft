import ConformalQFT.TwistedResponse

/-! Linear part of the extraction with fixed counterterms. No
counterterm survives in the singleton part of this difference. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Marks
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving JetN
open Volume (Adj At Supported Pol Activities small diskRate jpCost)
open Cluster Polymer Extraction Reblock Ins ActBound
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 6000
set_option Elab.async false
local instance (priority := high) extractFirstEq (n : ℕ) : DecidableEq (Volume.Site n) :=
  Classical.typeDecidableEq _

abbrev Items (a : ℕ) := Finset (Volume.Site a) ⊕ Finset (Volume.Site a)

def options (a : ℕ) [NeZero a] : Finset (Items a) := (polys univ).disjSum (small a)
def spanAt {a : ℕ} : Items a → Finset (Volume.Site a) := Sum.elim id id

variable {a : ℕ} [NeZero a] {v : Volume.Site a → ℂ} {F : Finset (Volume.Site a) → Volume.Site a → ℂ}
    {J H : Pol a ℂ} {X : Finset (Volume.Site a)} {x : Volume.Site a}
    {r R δ ρ : ℝ} {w : Pol a ℝ}

def diffTerm (v : Volume.Site a → ℂ) (F : Finset (Volume.Site a) → Volume.Site a → ℂ)
    (J H : Pol a ℂ) (C : Finset (Items a)) :=
  term Adj v J F (fun W i => (F W i)⁻¹) (small a) C -
    term Adj v H F (fun W i => (F W i)⁻¹) (small a) C

lemma diffTerm_left (Y : Finset (Volume.Site a)) :
    diffTerm v F J H {Sum.inl Y} = J Y - H Y := by
  have h : Valid Adj ({Sum.inl Y} : Finset (Items a)) := by
    simp [Valid,PW]
  simp only [diffTerm,term,if_pos h]
  have h₁ : ({Sum.inl Y} : Finset (Items a)).toLeft = {Y} := by ext; simp
  have h₂ : ({Sum.inl Y} : Finset (Items a)).toRight = ∅ := by ext; simp
  simp [h₁,h₂,supp,U,Extraction.wt,Kt]
  rw [prod_eq_one (fun _ hi => ((mem_sdiff.mp hi).2 (mem_sdiff.mp hi).1).elim),
    one_mul,one_mul,sub_sub_sub_cancel_right]

lemma diffTerm_right (Y : Finset (Volume.Site a)) :
    diffTerm v F J H {Sum.inr Y} = 0 := by
  unfold diffTerm term
  have h₁ : ({Sum.inr Y} : Finset (Items a)).toLeft = ∅ := by ext; simp
  split <;> simp [h₁]

lemma extract_first (hh : ∀ Y, x ∉ Y → J Y = H Y) (X : Finset (Volume.Site a)) :
    first spanAt (options a) (diffTerm v F J H) X = J X - H X := by
  rw [first,options,sum_filter,sum_disjSum]
  simp only [spanAt,Sum.elim_inl,Sum.elim_inr,id_eq,diffTerm_left,diffTerm_right,
    ite_self,sum_const_zero,add_zero,sum_ite_eq']
  split
  · rfl
  rename_i hn
  rw [hh _ (fun h => hn (mem_polys.mpr ⟨subset_univ _,⟨x,h⟩⟩)),sub_self]

lemma difference (v : Volume.Site a → ℂ) (F : Finset (Volume.Site a) → Volume.Site a → ℂ)
    (J H : Pol a ℂ) (X : Finset (Volume.Site a)) :
    extr Adj univ v J F (fun W i => (F W i)⁻¹) (small a) X -
      extr Adj univ v H F (fun W i => (F W i)⁻¹) (small a) X =
    Extraction.act Adj spanAt (options a) (diffTerm v F J H) X := by
  unfold extr Extraction.act
  rw [← sum_sub_distrib]
  rfl

def tagged (x : Volume.Site a) (v : Volume.Site a → ℂ)
    (F : Finset (Volume.Site a) → Volume.Site a → ℂ) (J H : Pol a ℂ) (Y : Finset (Volume.Site a)) :=
  if x ∈ Y then J Y - H Y else Kt Adj v H F (small a) Y

lemma tagged_eq (hh : ∀ Y, x ∉ Y → J Y = H Y) {C : Finset (Items a)} (hc : Valid Adj C) :
    let Y := Polymer.U C.toLeft
    let A := supp spanAt C
    diffTerm v F J H C =
      (if x ∈ Y then ∏ Z ∈ C.toLeft, tagged x v F J H Z else 0) *
        (Extraction.wt (newW v F (small a)) (A \ Y) *
          ∏ W ∈ C.toRight, (Extraction.wt (fun i => (F W i)⁻¹) ((A \ Y).filter (· ∈ W)) - 1)) := by
  intro Y A
  have ht (Z) : tagged x v F J H Z =
      if x ∈ Z then Kt Adj v J F (small a) Z - Kt Adj v H F (small a) Z
      else Kt Adj v H F (small a) Z := by
    simp only [tagged,Kt,sub_sub_sub_cancel_right]
  have hs (W) (hw : W ∈ C.toRight) : (A \ Y).filter (· ∈ W) = W \ Y := by
    have hsub : W ⊆ A := fun i hi => mem_biUnion.mpr ⟨_,mem_toRight.mp hw,hi⟩
    ext i
    simp only [mem_filter]
    exact ⟨fun hi => mem_sdiff.mpr ⟨hi.2,(mem_sdiff.mp hi.1).2⟩,fun hi =>
      ⟨mem_sdiff.mpr ⟨hsub (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩,(mem_sdiff.mp hi).1⟩⟩
  have hp := prod_difference (x := x) hc.1 (F := Kt Adj v J F (small a))
    (G := Kt Adj v H F (small a)) (fun Z hZ => by rw [Kt,Kt,hh Z hZ])
  have hh' : (∏ W ∈ C.toRight, (Extraction.wt (fun i => (F W i)⁻¹) ((A \ Y).filter (· ∈ W)) - 1)) =
       ∏ W ∈ C.toRight, (Extraction.wt (fun i => (F W i)⁻¹) (W \ Y) - 1) :=
    prod_congr rfl fun W hw => by rw [hs W hw]
  simp_rw [ht]
  rw [hh',diffTerm,term,term,if_pos hc,if_pos hc,← sub_mul,← mul_sub,hp,mul_assoc,
    mul_left_comm]
  rfl

def objectCost {a : ℕ} [NeZero a] (w : Pol a ℝ) (r : ℝ) : Items a → ℝ :=
  Sum.elim (w + jpCost a r) (fun _ => r)

lemma object_nonneg (hw : ∀ Y, 0 ≤ w Y) (hr : 0 ≤ r) (i : Items a) : 0 ≤ objectCost w r i := by
  rcases i with Y|Y
  · exact add_nonneg (hw _) (nact_nonneg (fun _ => hr) _)
  exact hr

lemma rate_pos (hR : 1 < R) : 0 ≤ diskRate R := by
  have : 0 < R := by linarith
  unfold diskRate; positivity

lemma jp_reduce (hδ : δ ∈ Set.Ioc (0:ℝ) 1) (hR : 1 < R) (hr : 0 ≤ r)
    (hv : diskRate R ≤ δ*r) (X : Finset (Volume.Site a)) :
    jpCost a (diskRate R) X ≤ δ * jpCost a r X := by
  unfold jpCost nact Extraction.act
  rw [mul_sum]
  refine sum_le_sum fun C hc => ?_
  have hne := (mem_filter.mp (mem_filter.mp hc).1).2.1
  simp only [if_true,prod_const]
  refine (pow_le_pow_left₀ (rate_pos hR) hv C.card).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_of_le_one hδ.1.le hδ.2 hne.card_pos.ne')
    (pow_nonneg hr _)

end
end ConformalQFT.Lattice.Mesh.Quotient.Marks
