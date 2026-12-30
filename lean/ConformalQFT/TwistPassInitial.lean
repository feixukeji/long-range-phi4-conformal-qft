import ConformalQFT.TwistPassShift

/-! Convergence of the unit insertion at a varying translation. The
untranslated unit used for the source correction also needs a bound. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Ordinary
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Cluster Polymer Extraction Ins
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5700
set_option Elab.async false

def Factors (κ α : ℝ) (u : ℕ → Layer) (v : Layer) :=
  (∀ X, Moves (fun n => (u n).K X) (v.K X) ∧ ShiftBound κ α X 1 (fun n => (u n).K X)) ∧
  (∀ x, Moves (fun n φ => (u n).V φ x) (fun φ => v.V φ x) ∧
    ShiftBound κ α {x} 1 (fun n φ => (u n).V φ x)) ∧
  ∀ x, Moves (fun n φ => (u n).tilde φ x) (fun φ => v.tilde φ x)

variable {κ α : ℝ} {L : ℕ} {u : ℕ → Layer} {v : Layer}
    {φ : ℕ → Sm} {ψ : Sm} {B X : Finset Blk}

lemma initial_moves (h : Factors κ α u v) (L : ℕ) (B X : Finset Blk) (hφ : Loc φ ψ) :
    Moves (fun n => initial L (u n) B (φ n) X) (initial L v B ψ X) := by
  intro r hr ξ η hξ
  simp only [initial]
  split
  · have hh := hξ.add (hφ.comp hr)
    exact tendsto_finsetSum _ fun _ _ =>
      (tendsto_finsetProd _ fun x _ => (h.2.1 x).1 r hr hh).mul
        (tendsto_finsetProd _ fun Y _ => (h.1 Y).1 r hr hh)
  exact tendsto_const_nhds

lemma site_product {s : Finset Blk} {d : ℕ} {f : Blk → ℕ → Sm → ℂ}
    (h : ∀ x ∈ s, Tame κ α {x} d (f x)) :
    Tame κ α s d (fun n ζ => ∏ x ∈ s, f x n ζ) := by
  have he : s.biUnion (fun x => {x}) = s := by ext; simp
  have hd : (s : Set Blk).PairwiseDisjoint (fun x => {x} : Blk → Finset Blk) :=
    fun _ _ _ _ hn => disjoint_singleton.mpr hn
  have hp := Tame.prod s _ hd h
  rw [he] at hp
  exact hp

lemma polymer_product (ho : Odd L) {s : Finset (Finset Blk)} {d : ℕ}
    {f : Finset Blk → ℕ → Sm → ℂ} (hd : PW (Apart (Tch L)) id s)
    (h : ∀ Y ∈ s, Tame κ α Y d (f Y)) :
    Tame κ α (U s) d (fun n ζ => ∏ Y ∈ s, f Y n ζ) :=
  Tame.prod s id (fun Y hy Z hz hn => apart_disjoint (tch_refl ho.pos) (hd Y hy Z hz hn)) h

lemma unit_bound (ho : Odd L) (hk : 0 < κ) (ha : 0 < α) (h : Factors κ α u v)
    (B X : Finset Blk) :
    ShiftBound κ α X 2 (fun n => initial L (u n) B 0 X) := by
  intro r hr φ ψ hφ
  simp only [initial,add_zero]
  split
  swap
  · exact Tame.zero ..
  unfold unitA
  refine Tame.sum _ (u := fun A n ζ =>
    (∏ x ∈ B \ U A, (u (r n)).V (φ n + ζ) x) * ∏ Y ∈ A, (u (r n)).K Y (φ n + ζ)) ?_
  intro A hA
  obtain ⟨hf,he⟩ := mem_filter.mp hA
  have hp := (mem_fams.mp (mem_filter.mp hf).1).2.2
  have h₁ := site_product (s := B \ U A)
    (f := fun x n ζ => (u (r n)).V (φ n + ζ) x) fun x _ => (h.2.1 x).2 r hr hφ
  have h₂ := polymer_product ho (s := A) (f := fun Y n ζ => (u (r n)).K Y (φ n + ζ))
    hp fun Y _ => (h.1 Y).2 r hr hφ
  refine (h₁.disjoint h₂ sdiff_disjoint).enlarge hk ha ?_ (by decide)
  rw [← he]
  exact union_subset_union (sdiff_subset) (Subset.refl _)

lemma initial_support (L : ℕ) (u : Layer) (B : Finset Blk) (ψ : Sm) (X : Finset Blk)
    (hn : ¬ B ⊆ X) : initial L u B ψ X = 0 := by
  funext φ
  exact if_neg (fun h => hn h.2)

end
end ConformalQFT.Lattice.Mesh.Quotient.Ordinary
