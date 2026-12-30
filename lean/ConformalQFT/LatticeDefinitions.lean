import ConformalQFT.Definitions
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Fin

/-! The lattice normalization, the finite-set specification, and the two
orders of limits used to define the phases. -/
open MeasureTheory Set Filter Topology
open scoped BoundedContinuousFunction
namespace ConformalQFT.Lattice
open ConformalPhi4
noncomputable section

abbrev Site := Fin 3 → ℤ
abbrev Spin := Site → ℝ
abbrev State := Measure Spin

def embed (z : Site) : R3 := WithLp.toLp 2 (fun i => (z i : ℝ))
def distance (z : Site) : ℕ := ∑ i, (z i).natAbs
def cube (n : ℕ) : Finset Site :=
  Fintype.piFinset fun _ => Finset.Icc (-(n:ℤ)) (n:ℤ)
def ball (n : ℕ) := (cube n).filter fun z => distance z ≤ n

def zone : Set R3 := {p | ∀ i, |p i| ≤ Real.pi}
def symbol (p : R3) := 2 * ∑ i, (1 - Real.cos (p i))
def kinetic (s : ℝ) (z : Site) :=
  (∫ p in zone, (symbol p)^s * Real.cos (∑ i, p i * (z i : ℝ))) / (2*Real.pi)^3
def variance (s : ℝ) := (∫ p in zone, (symbol p)^(-s)) / (2*Real.pi)^3
def coupling (s : ℝ) (z : Site) := if z = 0 then 0 else -kinetic s z

def potential (s g m t : ℝ) := g * wick4 (variance s) t + m * wick2 (variance s) t

def outside (s : ℝ) (E : Finset Site) (σ : Spin) (x : Site) (y : Site) :=
  if y ∈ E then 0 else coupling s (x-y) * σ y

def replace (E : Finset Site) (σ : Spin) (t : E → ℝ) : Spin :=
  fun x => if hx : x ∈ E then t ⟨x,hx⟩ else σ x

def energy (s g m h : ℝ) (E : Finset Site) (σ : Spin) (t : E → ℝ) : ℝ :=
  (∑ x : E, ∑ y : E, t x * kinetic s (x.val-y.val) * t y)/2 +
    ∑ x : E, (potential s g m (t x) - t x * (h + ∑' y, outside s E σ x.val y))

def specification (s g m h : ℝ) (E : Finset Site) (σ : Spin) : Measure (E → ℝ) :=
  volume.tilted (fun t => -energy s g m h E σ t)

/-- Finite marginals are absolutely continuous, with a sample-dependent
uniform bound on the averages of the squares in graph balls. -/
def Tempered (π : State) : Prop :=
  (∀ E : Finset Site, π.map (fun σ => fun x : E => σ x.val) ≪ volume) ∧
  ∀ᵐ σ ∂π, ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (∑ z ∈ ball n, (σ z)^2) ≤ C * (ball n).card

/-- DLR in the integral form π γ_E = π. The kernel keeps every exterior
coordinate fixed, so the test may include arbitrary exterior events. -/
def Gibbs (s g m : ℝ) (π : State) : Prop :=
  IsProbabilityMeasure π ∧ Tempered π ∧
  ∀ E : Finset Site,
    (∀ᵐ σ ∂π, (∀ x ∈ E, Summable (outside s E σ x)) ∧
      IsProbabilityMeasure (specification s g m 0 E σ)) ∧
    ∀ A : Set Spin, MeasurableSet A →
      let p := fun σ => specification s g m 0 E σ (replace E σ ⁻¹' A)
      AEMeasurable p π ∧ π A = ∫⁻ σ, p σ ∂π

def finiteLaw (s g m h : ℝ) (E : Finset Site) : State :=
  (specification s g m h E 0).map (replace E 0)

def StateLimit {ι : Type} (u : ι → State) (l : Filter ι) (π : State) : Prop :=
  IsProbabilityMeasure π ∧ ∀ f : Spin →ᵇ ℝ, Tendsto (fun i => ∫ σ, f σ ∂u i) l (𝓝 (∫ σ, f σ ∂π))

def Free (s g m : ℝ) (π : State) := StateLimit (fun n => finiteLaw s g m 0 (cube n)) atTop π
def Plus (s g m : ℝ) (π : State) :=
  ∃ u : ℝ → State, (∀ h > 0, StateLimit (fun n => finiteLaw s g m h (cube n)) atTop (u h)) ∧
    StateLimit u (𝓝[>] 0) π

def pair (π : State) (z : Site) := ∫ σ, σ 0 * σ z ∂π
def PairMoments (π : State) :=
  ∀ z, Integrable (fun σ => σ 0 * σ z) π ∧ 0 ≤ pair π z

def FiniteSusceptibility (s g m : ℝ) : Prop :=
  ∃ π : State, Free s g m π ∧ PairMoments π ∧ Summable (pair π)

def Magnetized (s g m : ℝ) : Prop :=
  ∃ π : State, Plus s g m π ∧ Integrable (fun σ => σ 0) π ∧ 0 < ∫ σ, σ 0 ∂π

def ScalingLimit (Δ : ℝ) (π : State) (ν : Law) : Prop :=
  ∃ X : ℝ → Spin → Config, (∀ Λ > 0, Measurable (X Λ) ∧
    ∀ᵐ σ ∂π, ∀ f : Test, HasSum
      (fun z => Λ^(Δ-3) * σ z * f (Λ⁻¹ • embed z)) (X Λ σ f)) ∧
    WeakLim (fun Λ => π.map (X Λ)) atTop ν

def Critical (ε g m : ℝ) (ν : Law) : Prop :=
  let s := power ε
  (∀ m' > m, FiniteSusceptibility s g m') ∧ (∀ m' < m, Magnetized s g m') ∧
  ∃ π : State, Gibbs s g m π ∧ (∀ π', Gibbs s g m π' → π' = π) ∧
    Free s g m π ∧ Plus s g m π ∧ PairMoments π ∧ ¬ Summable (pair π) ∧
    Integrable (fun σ => σ 0) π ∧ (∫ σ, σ 0 ∂π) = 0 ∧ ScalingLimit (dim ε) π ν

end
end ConformalQFT.Lattice
