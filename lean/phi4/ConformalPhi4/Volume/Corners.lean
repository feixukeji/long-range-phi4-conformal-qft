import ConformalPhi4.Volume.Coarse
import ConformalPhi4.Volume.StepCongr

/-! Concrete comparison of an arbitrary corner, including both extraction
coordinates and the anchor-dependent exponential source. -/
open Finset MeasureTheory
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical

variable {a : ℕ} [NeZero a] {X : Finset (Site a)} {f : Site a → Grid} {φ : Sm}
  {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε g m : ℝ}
  {A : D.Dynamics P ε} [NeZero P.L] {γ : Measure Sm}

abbrev Activities (a : ℕ) := Pol a (Sm → ℂ)

def evalData (A : D.Dynamics P ε) (k : Data A) (Y : Finset Blk) (ψ : Sm) :=
  k Y (restrictSmooth A.S.rg.σ A.S.rg.hσ Y ψ)

def fineCorner (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (φ : Sm)
    (j : E3 → ℝ) (k k' : Data A) (u v : ℂ) (Y : Finset Blk) (ζ : Sm) :=
  let ψ := down P.L ε φ + ζ
  evalData A (A.bulkInput g m n) Y ψ + u * weight A j ζ * evalData A k Y ψ +
    v * evalData A k' Y ψ

def fineP (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (φ : Sm) :=
  let c := D.P (scalingDimension ε) 0 1 0
  ordinaryP A.S.rg.hσ (quartic A g m n) (massTerm A g m n) c
    ((P.L:ℝ)^(-(2*scalingDimension ε))*c) (down P.L ε φ)

omit [NeZero P.L] in
set_option maxHeartbeats 1200000 in
theorem block_corner (ha : 29 ≤ a) (h : A.Critical g m) (n : ℕ) (hp : φ ∈ periodicSet a)
    (j : E3 → ℝ) (k k' : Data A) (u v : ℂ) {Z : Finset Blk} (hz : IsPoly P.L 1 Z) :
    let s := actual a A g m n φ
    BMS.finiteStep P.L A.J.M.P (nb Z) s.blockV (fineCorner A g m n φ j k k' u v)
      (fineP A g m n φ) s.blockF s.blockE Z = evalData A (corner A g m n j k k' u v) Z φ := by
  intro s
  unfold evalData corner
  simp only [if_pos hz]
  refine finiteStep_congr P.odd hz.2 ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [dif_pos hx,shrinkField_restrictSmooth]
    exact actual_blockV A g m n hp x
  · intro Y hy
    funext ζ
    rw [dif_pos hy,shrinkField_restrictSmooth]
    simp only [fineCorner,evalData,map_add,down,add_comm (restrictSmooth _ _ _ ζ)]
  · intro x hx
    funext ζ
    rw [dif_pos hx,shrinkField_restrictSmooth]
    unfold fineP ordinaryP
    rw [quartic_eq,massTerm_eq,ctAt,wick_next]
    have he : (A.J.D.C:E3 → ℝ) 0 = D.P (scalingDimension ε) 0 1 0 := wick_eq _
    rw [he]; rfl
  · intro l hl W hw
    rw [dif_pos hl,restrictField_restrictSmooth]
    exact actual_extract ha h n hp (hz.2 l hl) hw
  · intro l hl
    exact actual_vacuum ha h n φ (hz.2 l hl)

local instance (priority := high) cornerEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

theorem Lift.actual_corner (hx : Lift X f) (hc : Cluster.Conn Adj X)
    (ha : 29 ≤ a) (h : A.Critical g m) (n : ℕ) (hp : φ ∈ periodicSet a)
    (law : ShellLaw D (scalingDimension ε) a P.L γ)
    (j : E3 → ℝ) (k k' : Data A) (u v : ℂ) {K : Activities (a*P.L)}
    (hk : ∀ Y, Y.image (parent a P.L) ⊆ X → Copy P.L X f (K Y)
      (fineCorner A g m n φ j k k' u v (Y.image (lower P.L f)))) :
    (actual a A g m n φ).output γ K X =
      evalData A (corner A g m n j k k' u v) (X.image (upper f)) φ := by
  refine (hx.blockFormula A ha law (fineCorner A g m n φ j k k' u v) (fineP A g m n φ) hk ?_).trans
    (block_corner ha h n hp j k k' u v (hx.polymer hc P.odd.pos 1))
  intro i hi
  exact copy_p (by omega) P.odd hx (down_periodic P.odd.pos hp ε)
    A.S.rg.hσ (quartic A g m n) (massTerm A g m n) _ _ i hi

omit [NeZero a] [NeZero P.L] in
lemma Lift.relabel (hx : Lift X f) (hc : Cluster.Conn Adj X)
    (A : D.Dynamics P ε) (k : Data A) (φ : Sm) :
    evalData A (relabelRemainder P.L 0 1 k) (X.image (block 0 ∘ f)) φ =
      evalData A k (X.image (upper f)) φ := by
  have hy := hx.polymer hc P.odd.pos 0
  rw [evalData,relabelRemainder,dif_pos hy,layerFieldEquiv_restrictSmooth]
  change evalData A k ((X.image (block 0 ∘ f)).image (blockAtLayer 1)) φ = _
  rw [image_image]
  rfl

end
end ConformalPhi4.Volume
