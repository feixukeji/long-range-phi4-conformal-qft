import ConformalPhi4.WardPrincipal
import ConformalPhi4.WardFullSource
import ConformalPhi4.WardDistance

/-! §3. The inputs from the marked estimates concern infinite-lattice coefficients only.
The B9 and B11 sums below use the fixed background extraction, including its vacuum.
The torus, its limits and the estimates for the terminal gas do not enter these inputs. -/

open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Polymer Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}

abbrev Data (A : D.Dynamics P ε) := RemainderData A.S.rg.σ A.S.rg.hσ

def values {A : D.Dynamics P ε} (k : Family A) : Data A := fun X => (k X).toFun

def cover (L : ℕ) (B : Finset Blk) := B.image (up (L := L))

def Located (B : Finset Blk) (j : E3 → ℝ) : Prop :=
  Ward1.BC j ∧ ∀ x, j x ≠ 0 → ∃ b ∈ B, x ∈ cube b.pos

def mass (j : E3 → ℝ) := ∫ x, |j x|

def large (A : D.Dynamics P ε) (i : ℕ) (p κ : ℝ) (w : Data A) :=
  globalFieldNorm P.L i p A.S.rg.h κ w

def star (A : D.Dynamics P ε) (i : ℕ) (p : ℝ) (w : Data A) :=
  globalZeroNorm P.L i p A.S.rg.t w

def mixed (A : D.Dynamics P ε) (i : ℕ) (κ : ℝ) (w : Data A) :=
  max (star A i 0 w) (ENNReal.ofReal (ε^2) * large A i 0 κ w)

def AtMark (A : D.Dynamics P ε) (i : ℕ) (B : Finset Blk) (w : Data A) : Prop :=
  SupportedOnPolymers P.L i w ∧ (∀ X, ¬ B ⊆ X → ∀ φ, w X φ = 0) ∧
    ∀ X, Regular (w X)

def Input (A : D.Dynamics P ε) (κ : ℝ) (B : Finset Blk) (k : Family A) : Prop :=
  IsPoly P.L 0 B ∧ AtMark A 0 B (values k) ∧
    large A 0 0 κ (values k) ≠ ⊤ ∧ star A 0 0 (values k) ≠ ⊤

def weight (A : D.Dynamics P ε) (j : E3 → ℝ) (ζ : Sm) : ℂ :=
  Source.factor A.J.M.P (FluctuationLaw.smearSource j) 1 ζ

/-- Put the normalized source on the first distinguished factor only. The four
corners in the two scalar parameters suffice because each marked support contains
its anchor. Neither the potential differences nor the extraction are perturbed. -/
def corner (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (j : E3 → ℝ)
    (k k' : Data A) (a b : ℂ) : Data A := fun Z φ =>
  let u := A.input g m n
  let d := scalingDimension ε
  let ct := ctAt P.L ε A.J.D.cov
  let F₀ := stepF₀ P.L ε A.J.D.cov A.J.M.P u
  let F₁ := stepF₁ P.L ε A.J.D.cov A.J.M.P u
  let F := fun W l => if hl : l ∈ Z then
    F₀ W l + F₁ W l (restrictField (singleton_subset_iff.mpr hl) φ) else 0
  let E := fun l => ∑ W ∈ sm P.L l, F₀ W l
  let v := fun x => if hx : up (L := P.L) x ∈ Z then
    Complex.exp (-potential Set.univ u.g u.m ct
      (shrinkField P.odd d (X := {x}) (fun _ hy => (mem_singleton.mp hy).symm ▸ hx) φ))
    else 1
  let K := fun X ζ => if hX : ∀ x ∈ X, up (L := P.L) x ∈ Z then
    let ψ := restrictSmooth A.S.rg.σ A.S.rg.hσ X ζ + shrinkField P.odd d hX φ
    A.bulkInput g m n X ψ + a * weight A j ζ * k X ψ + b * k' X ψ
    else 0
  let p := fun x ζ => if hx : up (L := P.L) x ∈ Z then
    localP u.g u.m ((A.J.D.C : E3 → ℝ) 0) ct (restrictSmooth A.S.rg.σ A.S.rg.hσ {x} ζ)
      (shrinkField P.odd d (X := {x}) (fun _ hy => (mem_singleton.mp hy).symm ▸ hx) φ)
    else 0
  if IsPoly P.L 1 Z then finiteStep P.L A.J.M.P (nb Z) v K p F E Z else 0

def oneMark (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (j : E3 → ℝ) (k : Data A) : Data A :=
  corner A g m n j k 0 1 0 - corner A g m n j k 0 0 0

def merge (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (j : E3 → ℝ) (k k' : Data A) : Data A :=
  let f := corner A g m n j k k'
  f 1 1 - f 1 0 - f 0 1 + f 0 0

def Parity (A : D.Dynamics P ε) (s : ℂ) (k : Data A) : Prop :=
  ∀ X φ, k X (-φ) = s * k X φ

def part (A : D.Dynamics P ε) (s : ℂ) (k : Data A) : Data A :=
  fun X φ => (k X φ + s * k X (-φ)) / 2

def Costs (A : D.Dynamics P ε) (κ c : ℝ) (k w : Data A) : Prop :=
  large A 1 0 P.κ w ≤ ENNReal.ofReal c * large A 0 0 κ k ∧
  mixed A 1 P.κ w ≤ ENNReal.ofReal c * mixed A 0 κ k

/-- The polynomial in the first row of Lemma 3.3 is determined by matching at zero. -/
def coefficient (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (k : Data A) (X : Finset Blk) :=
  let u := A.input g m n
  let ct := ctAt P.L ε A.J.D.cov
  (∫ ζ, k X (restrictSmooth A.S.rg.σ A.S.rg.hσ X ζ) ∂A.J.M.P) *
    Complex.exp (potential Set.univ u.g u.m ct (0 : BMS.Field A.S.rg.σ A.S.rg.hσ X))

def constantTerm (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (k : Data A) : Data A :=
  fun Z φ =>
    let u := A.input g m n
    if IsPoly P.L 1 Z then
      (∑ X ∈ (kids P.L Z).powerset.filter (fun X => X.card ≤ 8 ∧ cover P.L X = Z),
        coefficient A g m n k X) *
      Complex.exp (-coarsePotentialAll P.L ε A.J.D.cov u.g u.m φ)
    else 0
where
  coarsePotentialAll {σ : ℕ} {hσ : 2 ≤ σ} {Z : Finset Blk} (L : ℕ) (e : ℝ)
      (C : Cov) (a b : ℂ) (ψ : BMS.Field σ hσ Z) :=
    ∑ l ∈ Z, if hl : l ∈ Z then
      coarsePotential L e C a b (restrictField (singleton_subset_iff.mpr hl) ψ) else 0

/-- Lemma 3.1, with the radius of the source ball fixed before choosing its constant. -/
def SourceEstimate (D : DCutoff) (P : Plan N) (ε R C : ℝ) : Prop :=
  ∀ (A : D.Dynamics P ε) (g m : ℝ), A.Critical g m → ∀ (n : ℕ)
    (κ : ℝ), (κ = P.κ ∨ κ = 2*P.κ) → ∀ (B : Finset Blk) (k : Family A),
    Input A κ B k → ∀ j, Located B j → mass j ≤ R →
    let w := oneMark A g m n j (values k)
    let e := w - oneMark A g m n 0 (values k)
    AtMark A 1 (cover P.L B) w ∧ Costs A κ (C * mass j) (values k) e ∧
      ∀ s : ℂ, (s = 1 ∨ s = -1) → Parity A s (values k) →
        Costs A κ (C * (mass j)^2) (values k) (part A s e)

/-- Only the enlarged input regulator is needed in addition to the existing
unweighted step estimates. -/
def ShiftEstimate (D : DCutoff) (P : Plan N) (ε C : ℝ) : Prop :=
  ∀ (A : D.Dynamics P ε) (g m : ℝ), A.Critical g m → ∀ (n : ℕ)
    (B : Finset Blk) (k : Family A), Input A (2*P.κ) B k →
    Costs A (2*P.κ) C (values k) (oneMark A g m n 0 (values k))

/-- Lemma 3.2 for one source on the first mark. BlockGap uses the max norm,
so any admissible d is a lower bound for the Euclidean distance as well. -/
def MergeEstimate (D : DCutoff) (P : Plan N) (ε p R C : ℝ) : Prop :=
  ∀ (A : D.Dynamics P ε) (g m : ℝ), A.Critical g m → ∀ (n : ℕ)
    (B B' : Finset Blk) (k k' : Family A),
    Input A P.κ B k → Input A P.κ B' k' → Apart (Tch P.L) B B' →
    ∀ j, Located B j → mass j ≤ R →
    let U := cover P.L B
    let V := cover P.L B'
    let w := merge A g m n j (values k) (values k')
    AtMark A 1 (U ∪ V) w ∧ ∀ d : ℝ, 0 ≤ d → (d = 0 ∨ BlockGap U V d) →
      let a := ENNReal.ofReal (C * (2:ℝ)^(-d/2))
      large A 1 p P.κ w ≤ a * large A 0 0 P.κ (values k) * large A 0 0 P.κ (values k') ∧
      mixed A 1 P.κ w ≤ a * large A 0 0 P.κ (values k) * mixed A 0 P.κ (values k')

/-- Lemma 3.3, constant row only. T.bare is the actual principal sum, without
the vacuum factor. The two gains are on the unenhanced output weights. -/
def ProjectionEstimate (D : DCutoff) (P : Plan N) (ε K C : ℝ) : Prop :=
  ∀ (A : D.Dynamics P ε) (g m : ℝ), A.Critical g m → ∀ (n : ℕ)
    (B : Finset Blk) (k : Family A), Input A P.κ B k → (cover P.L B).card ≤ 8 →
    ∀ y ∈ B, ∀ (H : Family A) (T : StepLine A.J.M P.odd (A.input g m n) H k y),
    values H = A.bulkInput g m n →
    let h := large A 0 0 P.κ (values k)
    let z := star A 0 0 (values k) + ENNReal.ofReal (C * ε^(9/4:ℝ)) * h
    let w := T.bare - constantTerm A g m n (values k)
    ∀ γ : ℝ, (γ = scalingDimension ε ∨
      (Parity A 1 (values k) ∧ γ = 2 * scalingDimension ε)) →
      large A 1 0 P.κ w ≤ ENNReal.ofReal (K * (P.L:ℝ)^(-γ)) * h ∧
      star A 1 0 w ≤ ENNReal.ofReal (K * (P.L:ℝ)^(-γ)) * z

/-- K is chosen before L. All other constants are chosen after L and before
ε. No finite-volume identity or limit is part of this interface. -/
structure MarkInput (D : DCutoff) (P : Plan N) (K : ℝ) : Prop where
  source : ∃ C : ℝ → ℝ, ∀ᶠ ε in 𝓝[>] 0, ∀ R : ℝ, 0 ≤ R →
    0 < C R ∧ SourceEstimate D P ε R (C R)
  shift : ∃ C > 0, ∀ᶠ ε in 𝓝[>] 0, ShiftEstimate D P ε C
  merge : ∀ p : ℝ, p ≤ 10 → ∃ C : ℝ → ℝ, ∀ᶠ ε in 𝓝[>] 0,
    ∀ R : ℝ, 0 ≤ R → 0 < C R ∧ MergeEstimate D P ε p R (C R)
  projection : ∃ C > 0, ∀ᶠ ε in 𝓝[>] 0, ProjectionEstimate D P ε K C

end
end ConformalPhi4.Volume
