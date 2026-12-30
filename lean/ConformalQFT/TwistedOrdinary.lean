import ConformalQFT.TwistedIteration
import ConformalQFT.TwistWrap
import ConformalQFT.TwistRoot

/-! The ordinary-lattice version of the source recursion. Every
coefficient is calculated on finite block sets before passing to the
limit in the number of marked steps. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (block down nextRegion regionAt)
open scoped SchwartzMap
noncomputable section

def wrapped {B : Finset Blk} {H : Sm} (h : Volume.Confined B H) (a : ℕ) : Sm :=
  if ha : a ≠ 0 then
    let _ : NeZero a := ⟨ha⟩
    signedWrap a h.compact
  else 0

lemma wrapped_eq {B : Finset Blk} {H : Sm} (h : Volume.Confined B H) (a : ℕ) [NeZero a] :
    wrapped h a = signedWrap a h.compact := by rw [wrapped,dif_pos (NeZero.ne a)]

namespace Ordinary

abbrev Mark := Finset Blk → Sm → ℂ
abbrev Data := ℂ × Mark

structure Layer where
  P : Measure Sm
  V : Sm → Blk → ℂ
  K : Mark
  tilde : Sm → Blk → ℂ
  F : Sm → Finset Blk → Blk → ℂ
  E : Blk → ℂ

def layer (S : System) (g m : ℝ) (k : ℕ) : Layer where
  P := S.P k
  V := blockWeight (depth S k) (S.run g m k).g (S.run g m k).m (C S k 0)
  K := evalBulk S g m k
  tilde := blockWeight (depth S k) (S.run g m k).g (S.run g m k).m (b S k)
  F := localFull S g m k
  E := fun x => ∑ W ∈ sm S.L x, localZero S g m k W x

def initial (L : ℕ) (u : Layer) (B : Finset Blk) (ψ : Sm) : Mark :=
  fun X φ => if IsPoly L 0 X ∧ B ⊆ X then
    Ins.unitA (Tch L) X (u.V (φ+ψ)) (fun Y => u.K Y (φ+ψ)) B X else 0

def corner (L : ℕ) (ε : ℝ) (u : Layer) (j : Sm → ℂ) (W : Mark)
    (X : Finset Blk) (φ : Sm) :=
  let Z := X.image (blockAtLayer 1)
  let η := down L ε φ
  BMS.finiteStep L u.P (nb Z) (u.tilde η)
    (fun Y ζ => u.K Y (η+ζ) + j ζ * W Y (η+ζ))
    (fun x ζ => u.V (η+ζ) x - u.tilde η x) (u.F φ) u.E Z

def applyMark (L : ℕ) (ε : ℝ) (u : Layer) (B : Finset Blk) (j : Sm → ℂ) (W : Mark) : Mark :=
  fun X φ => if IsPoly L 0 X ∧ nextRegion L B ⊆ X then
    corner L ε u j W X φ - corner L ε u 0 0 X φ else 0

def charge (L : ℕ) (u : Layer) (B : Finset Blk) (W : Mark) : ℂ :=
  if B = center then ∑ X ∈ sm L (block 0 0), ∫ ζ, W X ζ ∂u.P else 0

def update (L : ℕ) (ε : ℝ) (u v : Layer) (B : Finset Blk) (j : Sm → ℝ) (p : Data) : Data :=
  let α := charge L u B p.2
  let U := initial L u B 0
  let U' := initial L v (nextRegion L B) 0
  (p.1 + α, (applyMark L ε u B (exponent j) p.2 - α • U') +
    p.1 • applyMark L ε u B (error j) U)

def run (L : ℕ) (ε : ℝ) (u : ℕ → Layer) (B : Finset Blk) (j : Sm → ℝ) (ψ : Sm) : ℕ → Data
  | 0 => (0,initial L (u 0) B ψ)
  | i+1 => update L ε (u i) (u (i+1)) (regionAt L B i)
      (source L ε j i) (run L ε u B j ψ i)

def meshRun (S : System) (g m : ℝ) (k : ℕ) :=
  run S.L S.ε (fun i => layer S g m (k+i))

end Ordinary
end
end ConformalQFT.Lattice.Mesh.Quotient
