import ConformalPhi4.Volume.Windows

/-! The same finite chart computes a torus subgas and an autonomous
subgas. Both comparisons have errors controlled by the width of the buffer. -/
open Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical

variable {a r s d : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {X Λ : Finset Blk}

theorem endK_lift (h : A.Critical g m) (ha : 29 ≤ a) (n : ℕ) {Y : Finset (Site a)}
    {f : Site a → Grid} (hf : Lift Y f) :
    endK a A g m n Y = plainK A g m n (Y.image (block 0 ∘ f)) := by
  rw [endK,torusK_eq h n ha hf (periodic_zero _),evalData,map_zero]; rfl

omit [NeZero a] in
lemma project_size (ha : 2*s+2 ≤ a) (hx : X ⊆ window s) :
    (project a X).card = X.card :=
  le_antisymm card_image_le (by
    have hu := card_image_le (s := project a X) (f := block 0 ∘ unchart a s)
    rwa [chart_section ha hx] at hu)

local instance (priority := high) cmpEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

theorem window_ratio (h : A.Critical g m) (n : ℕ) (ha : 29 ≤ a) (hs : 2*s+2 ≤ a)
    (hx : X ⊆ window s) :
    endRatio Adj (chart a s) (fun _ => zeroV A g m n) (endK a A g m n) (project a X) =
      plainRatio A g m n (window s) X := by
  let f := extend (chart a s) (unchart a s)
  let p := block 0 ∘ f
  obtain ⟨hf,he⟩ := (chart_lift hs).extend
  have hi : Function.Injective p := by
    intro i j hij
    rw [← he i,← he j]
    exact congrArg _ (congrArg Blk.pos hij)
  have ht : ∀ i ∈ chart a s, ∀ j ∈ chart a s, Tch P.L (p i) (p j) ↔ Adj i j :=
    fun _ hi _ hj => (tch_same P.odd.pos 0 _ _).trans (hf.adj_iff hi hj).symm
  have hsub (Y) (hy : Y ⊆ window s) : project a Y ⊆ chart a s := by
    rw [← project_chart]; exact projection_subset a hy
  have hp (Y) (hy : Y ⊆ window s) : (project a Y).image p = Y := by
    refine Eq.trans (image_congr ?_) (chart_section hs hy)
    intro i hi
    exact congrArg (block 0) (if_pos (hsub _ hy hi))
  have heq := ratio_image hi ht (hsub _ hx) (zeroV A g m n)
    (k := endK a A g m n) (k' := plainK A g m n)
    (fun _ hy => (endK_lift h ha n (hf.mono hy)).symm)
  have hu := hp (window s) subset_rfl
  rw [project_chart] at hu
  rw [hu,hp _ hx] at heq
  exact heq.symm

def boundaryCost (P : Plan N) (ε : ℝ) (X : Finset Blk) (d : ℕ) :=
  2^X.card * (2/Real.log 2) * (6*endCost P ε/2^d)

lemma boundary_vanish (P : Plan N) (ε : ℝ) (X : Finset Blk) :
    Tendsto (boundaryCost P ε X) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := 6*endCost P ε)).div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℝ)<2))
  unfold boundaryCost
  simpa only [mul_zero] using h.const_mul (2^X.card * (2/Real.log 2))

omit [NeZero P.L] in
theorem plain_compare (room : TerminalRoom A) (hc : A.Critical g m) (n : ℕ)
    (hl : ∀ x ∈ Λ, x.lev = 0) (hx : X ⊆ window r)
    (hs : r+d+1 ≤ s) (hΛ : window s ⊆ Λ) :
    |plainRatio A g m n Λ X - plainRatio A g m n (window s) X| ≤ boundaryCost P ε X d :=
  (endGas_plain room hc n hl).boundary hΛ (hx.trans (window_mono (by omega)))
    (window_buffer P.odd.pos hl hx hs)

theorem torus_compare (room : TerminalRoom A) (hc : A.Critical g m) (n : ℕ)
    (ha : 29 ≤ a) (hx : X ⊆ window r) (hs : r+d+1 ≤ s) (has : 2*s+2 ≤ a) :
    |terminal a A g m n (project a X) - plainRatio A g m n (window s) X| ≤ boundaryCost P ε X d := by
  have hX : X ⊆ window s := hx.trans (window_mono (by omega))
  have hsub : project a X ⊆ chart a s := by
    rw [← project_chart]; exact projection_subset _ hX
  have h := (endGas_periodic room hc n ha).boundary (subset_univ _) hsub (chart_buffer hx hs has)
  rw [window_ratio hc n ha has hX,project_size has hX] at h
  exact h

end
end ConformalPhi4.Volume
