import ConformalQFT.BridgeMark

/-! Finite paths of shells. The law of each periodic shell is chosen
independently of the external field and of the accumulated mark. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (Activities Local Supported Carries down regionAt)
open Mesh.Quotient (PairData source)
noncomputable section
set_option maxRecDepth 5800
set_option maxHeartbeats 1500000

abbrev Family := (a : ℕ) → [NeZero a] → Activities a

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε : ℝ} (A : D.Dynamics P ε)

def law (J : A.S.rg.Shell) (a : ℕ) :=
  if h : 3 ≤ a then (periodic_exists J.M P.odd.pos h).choose else Measure.dirac 0

lemma law_good [NeZero P.L] (J : A.S.rg.Shell) (hv : Available P ε)
    {a : ℕ} [NeZero a] (ha : 3 ≤ a) : GoodLaw A J a (law A J a) := by
  rw [law,dif_pos ha]
  have hγ := (periodic_exists J.M P.odd.pos ha).choose_spec
  exact ⟨hγ,fun _ _ hx => periodic_lift J.M P.odd.pos ha hγ hx,hv J.D J.M ha hγ⟩

def valid (y : A.S.rg.Point) (C : Sm) (K : Family) :=
  ∀ a : ℕ, ∀ [NeZero a], 29 ≤ a → Uniform A (K a) ∧ Aligned A y C (K a)

variable [NeZero P.L]

def advance (J : A.S.rg.Shell) (y : A.S.rg.Point) (K : Family) : Family :=
  fun a _ => update A J y (law A J a) (K (a*P.L))

variable (J : ℕ → A.S.rg.Shell) (x : ℕ → A.S.rg.Point) (K : ℕ → Family)

def Path (n : ℕ) :=
  (∀ i ≤ n, A.S.rg.size (x i) ≤ 1/4 ∧ valid A (x i) (J i).D.C (K i)) ∧
  ∀ i < n, (J i).flow.f (x i) = x (i+1) ∧ (J i).D.Cp = (J (i+1)).D.C ∧
    advance A (J i) (x i) (K i) = K (i+1)

def march (B : Finset Blk) (j : Sm → ℝ) (ψ : ℕ → Sm) :
    ℕ → (a : ℕ) → [NeZero a] → PairData a
  | 0, a, _ => (0,seed A (x 0) ((J 0).D.cov.C 0) (K 0 a) B (ψ a))
  | i+1, a, _ => transfer A (J i) (x i) (law A (J i) a) (K i (a*P.L))
      (regionAt P.L B i) (source P.L ε j i) (march B j ψ i (a*P.L))

def layers (i : ℕ) :=
  Mesh.Quotient.Ordinary.continuousLayer P.L ε (J i).D.cov (J i).M.P (A.S.rg.input (x i))

def plain (B : Finset Blk) (f : Test) (ψ : Sm) :=
  Mesh.Quotient.Ordinary.run P.L ε (layers A J x) B
    (FluctuationLaw.smearSource (f ∘ DCutoff.euclid)) ψ

def wrapped {B : Finset Blk} {H : Sm} (h : Volume.Confined B H) (a : ℕ) : Sm :=
  if ha : a ≠ 0 then
    let _ : NeZero a := ⟨ha⟩
    Volume.wrap a h.compact
  else 0

def marked (y : A.S.rg.Point) (c : ℝ) {a : ℕ} [NeZero a] (U W : Activities a) (φ : Sm) :=
  Volume.Marked (onSite A y c φ) (Volume.atField U φ) (Volume.atField W φ)

def value (y : A.S.rg.Point) (c : ℝ) {a : ℕ} [NeZero a] (U : Activities a)
    (j : Sm → ℝ) (p : PairData a) (φ : Sm) :=
  Mesh.Quotient.exponent j φ * (p.1 * gas A y c U φ + marked A y c U p.2 φ)

end
end ConformalQFT.Lattice.Bridge
