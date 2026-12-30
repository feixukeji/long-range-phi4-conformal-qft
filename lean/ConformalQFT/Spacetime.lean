import ConformalQFT.OSDefinitions
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Analysis.Matrix.Normed

/-! Lorentzian conformal geometry in the projective null cone.
Paths start at the identity. A representation on paths constant on
endpoint-preserving homotopies is a representation of the universal cover. -/
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace SchwartzMap Matrix
namespace ConformalQFT.Spacetime
open ConformalPhi4
noncomputable section

abbrev TubePoint := Fin 3 → ℂ
abbrev Ambient := Fin 5 → ℝ
abbrev GroupMatrix := Matrix (Fin 5) (Fin 5) ℝ

def interval (x : R3) := (x 1)^2 + (x 2)^2 - (x 0)^2
def pairing (p x : R3) := p 0*x 0 - p 1*x 1 - p 2*x 2
def forward := {x : R3 | 0 ≤ x 0 ∧ interval x ≤ 0}
def timelike (x : R3) := 0 < x 0 ∧ interval x < 0
def imag (z : TubePoint) : R3 := WithLp.toLp 2 (fun i => (z i).im)

def wick (x : R3) : TubePoint := ![(x 0:ℂ)*Complex.I,x 1,x 2]
def above (x : R3) (a : ℝ) : TubePoint := ![(x 0:ℂ)+(a:ℂ)*Complex.I,x 1,x 2]
def ordered {n : ℕ} (x : Fin n → R3) := StrictMono (fun i => x i 0)
def tube (n : ℕ) :=
  {z : Fin n → TubePoint | ∀ i j, i < j → timelike (imag (z j - z i))}
def separated (f g : Test) := ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, 0 < interval (x-y)

def metric (u : Ambient) :=
  (u 1)^2 + (u 2)^2 - (u 0)^2 + 2 * u 3 * u 4
def sectionPoint (x : R3) : Ambient :=
  ![x 0,x 1,x 2,1,-interval x/2]
def denominator (A : GroupMatrix) (x : R3) := (A *ᵥ sectionPoint x) 3
def chart (A : GroupMatrix) (x : R3) : R3 :=
  WithLp.toLp 2 (fun i => (A *ᵥ sectionPoint x) (i.castAdd 2) / denominator A x)
def SO := {A : GroupMatrix | A.det = 1 ∧ ∀ u, metric (A *ᵥ u) = metric u}
abbrev Time := Set.Icc (0:ℝ) 1
abbrev Lift := {p : C(Time, GroupMatrix) // p 0 = 1 ∧ ∀ t, p t ∈ SO}
def endpoint (p : Lift) : GroupMatrix := p.val 1
def equivalent (p q : Lift) :=
  ∃ h : C(Time × Time, GroupMatrix), (∀ u, h u ∈ SO) ∧
    (∀ t, h (0,t) = p.val t ∧ h (1,t) = q.val t) ∧
    ∀ r, h (r,0) = 1 ∧ h (r,1) = endpoint p

def poincare (p : Lift) : Prop := ∀ t x, denominator (p.val t) x = 1
def isTranslation (p : Lift) (a : R3) : Prop :=
  poincare p ∧ ∀ x, chart (endpoint p) x = x + a

/-- A pushforward of a real test density on a patch where the conformal
factor is positive. The support condition excludes any other branch. -/
def transforms (Δ : ℝ) (A : GroupMatrix) (f g : Test) : Prop :=
  (∀ x ∈ tsupport f, 0 < denominator A x) ∧
  tsupport g ⊆ chart A '' tsupport f ∧
  ∀ x ∈ tsupport f, g (chart A x) = denominator A x ^ (3-Δ) * f x

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def UnitaryAction (U : Lift → H ≃ₗᵢ[ℂ] H) (Ω : H) : Prop :=
  (∀ p q, equivalent p q → U p = U q) ∧
  (∀ p q r : Lift, (∀ t, r.val t = p.val t * q.val t) → U r = (U q).trans (U p)) ∧
  (∀ v, Continuous (fun p => U p v)) ∧ ∀ p, U p Ω = Ω

def Covariant (Δ : ℝ) (U : Lift → H ≃ₗᵢ[ℂ] H) (V : List Test → H) : Prop :=
  (∀ p : Lift, poincare p → ∀ f g, List.Forall₂ (transforms Δ (endpoint p)) f g →
    U p (V f) = V g) ∧
  ∀ R > (0:ℝ), ∀ n : ℕ, ∃ N : Set Lift, IsOpen N ∧
    (∀ p : Lift, (∀ t, p.val t = 1) → p ∈ N) ∧
    ∀ p ∈ N, (∀ x ∈ Metric.closedBall (0:R3) R, 0 < denominator (endpoint p) x) ∧
    ∀ f : List Test, f.length = n →
      (∀ u ∈ f, tsupport u ⊆ Metric.closedBall (0:R3) R) →
      (∃ g, List.Forall₂ (transforms Δ (endpoint p)) f g) ∧
      ∀ g, List.Forall₂ (transforms Δ (endpoint p)) f g → U p (V f) = V g

def TranslationSpectrum (U : Lift → H ≃ₗᵢ[ℂ] H) (Ω : H) : Prop :=
  (∀ a : R3, ∃ p : Lift, isTranslation p a) ∧
  (∀ v, (∀ a p, isTranslation p a → U p v = v) → ∃ c : ℂ, v = c • Ω) ∧
  ∀ v : H, ∃ ρ : Measure R3, IsFiniteMeasure ρ ∧ ρ forwardᶜ = 0 ∧
    ∀ a p, isTranslation p a →
    ⟪v,U p v⟫_ℂ = ∫ k, Complex.exp ((pairing k a : ℂ) * Complex.I) ∂ρ

/-- Vacuum products on the common polynomial domain. Hermiticity makes
left multiplication well defined on linear combinations of these vectors. -/
def ScalarField (V : List Test → H) : Prop :=
  ‖V []‖ = 1 ∧ Dense (Submodule.span ℂ (range V) : Set H) ∧
  (∀ f u v, ⟪V (f :: u),V v⟫_ℂ = ⟪V u,V (f :: v)⟫_ℂ) ∧
  (∀ n, ∃ W : Kernel n →L[ℂ] H, ∀ f : Fin n → Test,
    ∃ k : Kernel n, (∀ x, k x = ∏ i, (f i (x i) : ℂ)) ∧ W k = V (List.ofFn f)) ∧
  ∀ f g, separated f g → ∀ u, V (f :: g :: u) = V (g :: f :: u)

def WickRotation (S : Moments) (V : List Test → H) : Prop :=
  ∀ n, ∃ W : (Fin n → TubePoint) → ℂ,
    AnalyticOnNhd ℂ W (tube n) ∧
    (∀ x : Fin n → R3, ordered x → W (wick ∘ x) = (S n x : ℂ)) ∧
    ∀ f : Fin n → Test,
      let h := fun (r : ℝ) (x : Fin n → R3) =>
        (∏ i, (f i (x i) : ℂ)) * W (fun i => above (x i) ((i.val:ℝ)*r))
      (∀ r > 0, Integrable (h r)) ∧
      Tendsto (fun r => ∫ x, h r x) (𝓝[>] 0) (𝓝 ⟪V [],V (List.ofFn f)⟫_ℂ)

def Reconstruction (Δ : ℝ) (S : Moments) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (V : List Test → H) (U : Lift → H ≃ₗᵢ[ℂ] H),
    ScalarField V ∧ WickRotation S V ∧ UnitaryAction U (V []) ∧
    TranslationSpectrum U (V []) ∧ Covariant Δ U V

end
end ConformalQFT.Spacetime
