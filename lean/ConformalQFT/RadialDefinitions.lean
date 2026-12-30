import ConformalQFT.OSDefinitions
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! A dense presentation of the radial Hilbert space by point insertions.
The spectral bounds are in semigroup form. -/
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ComplexConjugate
namespace ConformalQFT.Radial
open ConformalPhi4
noncomputable section

structure Tuple where
  n : ℕ
  x : Fin n → R3
  distinct : x ∈ Conf (Fin n) R3
  inside : ∀ i, ‖x i‖ ∈ Ioo (0:ℝ) 1

def empty : Tuple := ⟨0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

def kernel (Δ : ℝ) (S : Moments) (x y : Tuple) : ℝ :=
  (∏ i, ‖x.x i‖^(-2*Δ)) * S (x.n + y.n) (Fin.append (J ∘ x.x) y.x)

def octahedral (A : R3 ≃ₗᵢ[ℝ] R3) : Prop :=
  A.toLinearEquiv.det = 1 ∧
  ∀ i : Fin 3, ∃ j : Fin 3, ∃ a : ℝ, |a| = 1 ∧
    A (EuclideanSpace.single i 1) = EuclideanSpace.single j a

def rotate (A : R3 ≃ₗᵢ[ℝ] R3) (x : Tuple) : Tuple :=
  ⟨x.n,A ∘ x.x,A.injective.comp x.distinct,fun i => by simpa using x.inside i⟩

def shrink (x : Tuple) (r : ℝ) (hr : r ∈ Ioc (0:ℝ) 1) : Tuple :=
  ⟨x.n,fun i => r • x.x i,fun i j he =>
    x.distinct (smul_right_injective R3 hr.1.ne' he),fun i => by
      have hi := x.inside i
      rw [norm_smul_of_nonneg hr.1.le]
      exact ⟨mul_pos hr.1 hi.1,(mul_le_of_le_one_left hi.1.le hr.2).trans_lt hi.2⟩⟩

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def vacuumOrthogonal (Ω v : H) := ⟪Ω,v⟫_ℂ = 0

/-- The range of the product of the two parity projections and `1-Π`.
For a finite unitary group the kernel of the average is exactly the
orthogonal complement of the invariant subspace. -/
def anisotropic (R : (R3 ≃ₗᵢ[ℝ] R3) → H ≃ₗᵢ[ℂ] H) (F : H ≃ₗᵢ[ℂ] H) (v : H) : Prop :=
  F v = v ∧ R (LinearIsometryEquiv.neg ℝ) v = v ∧
    ∀ w : H, (∀ A, octahedral A → R A w = w) → ⟪w,v⟫_ℂ = 0

def Realizes (Δ : ℝ) (S : Moments) (V : Tuple → H) (D : ℝ → H →L[ℂ] H)
    (R : (R3 ≃ₗᵢ[ℝ] R3) → H ≃ₗᵢ[ℂ] H) (F : H ≃ₗᵢ[ℂ] H) : Prop :=
  Dense (Submodule.span ℂ (range V) : Set H) ∧
  (∀ x y, ⟪V x,V y⟫_ℂ = (kernel Δ S x y : ℂ)) ∧
  (∀ x, F (V x) = ((-1:ℂ)^x.n) • V x) ∧
  (∀ A x, R A (V x) = V (rotate A x)) ∧
  (∀ v, ContinuousOn (fun t => D t v) (Ici 0)) ∧
  (∀ t ≥ 0, IsSelfAdjoint (D t) ∧ ‖D t‖ ≤ 1 ∧
    ∀ x : Tuple, ∀ hr : Real.exp (-t) ∈ Ioc (0:ℝ) 1,
      D t (V x) = Real.exp (-t * Δ * x.n) • V (shrink x _ hr)) ∧
  (∀ v, D 0 v = v) ∧ ∀ t ≥ 0, ∀ u ≥ 0, ∀ v, D (t+u) v = D t (D u v)

def Spectrum (Δ : ℝ) (S : Moments) : Prop :=
  3 < 2 * Δ + 2 - 2/50 ∧
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (V : Tuple → H) (D : ℝ → H →L[ℂ] H)
    (R : (R3 ≃ₗᵢ[ℝ] R3) → H ≃ₗᵢ[ℂ] H) (F : H ≃ₗᵢ[ℂ] H),
    Realizes Δ S V D R F ∧ ∀ t ≥ 0, ∀ v,
      (vacuumOrthogonal (V empty) v → ‖D t v‖ ≤ Real.exp (-t * (Δ - 1/50)) * ‖v‖) ∧
      (anisotropic R F v → ‖D t v‖ ≤ Real.exp (-t * (2 * Δ + 2 - 2/50)) * ‖v‖)

end
end ConformalQFT.Radial
