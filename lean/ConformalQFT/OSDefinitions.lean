import ConformalQFT.Definitions

/-! The Schwinger distributions and Euclidean axioms. For reflection
positivity we use the full positive-time test space; in particular this
includes the test functions flat at the boundary of the ordered region. -/
open MeasureTheory Filter Topology Set
open scoped SchwartzMap ComplexConjugate
namespace ConformalQFT
open ConformalPhi4
noncomputable section

abbrev Kernel (n : ℕ) := 𝓢(Fin n → R3,ℂ)

def TemperedMoments (S : Moments) : Prop :=
  ∀ n, (∀ f : Kernel n, Integrable (fun x => f x * (S n x : ℂ))) ∧
    ∃ T : Kernel n →L[ℂ] ℂ, ∀ f, T f = ∫ x, f x * (S n x : ℂ)

def E1 (S : Moments) : Prop :=
  ∀ (n : ℕ) (A : R3 ≃ₗᵢ[ℝ] R3) (b : R3) (x : Fin n → R3),
    x ∈ Conf (Fin n) R3 → S n (fun i => A (x i) + b) = S n x

def E3 (S : Moments) : Prop :=
  ∀ (n : ℕ) (p : Equiv.Perm (Fin n)) (x : Fin n → R3),
    x ∈ Conf (Fin n) R3 → S n (x ∘ p) = S n x

def NoPairing (S : Moments) : Prop :=
  ¬ ((∀ x, S 1 x = 0) ∧ ∀ (n : ℕ) (x : Fin (n+2) → R3), x ∈ Conf (Fin (n+2)) R3 →
    S (n+2) x = ∑ i : Fin (n+1), S 2 ![x 0, x i.succ] *
      S n (fun j => x (i.succAbove j).succ))

def positiveTimes {n : ℕ} (x : Fin n → R3) := ∀ i, 0 < x i 0

def timePlane : Plane := ⟨EuclideanSpace.single 0 1,by simp,0⟩

def reflectedPair (S : Moments) {n m : ℕ} (f : Kernel n) (g : Kernel m) : ℂ :=
  ∫ xy : (Fin n → R3) × (Fin m → R3),
    conj (f xy.1) * g xy.2 *
      (S (n+m) (Fin.append (timePlane.θ ∘ xy.1) xy.2) : ℂ)

/-- Reversal of the order in the reflected tuple is immaterial by E3. -/
def E2 (S : Moments) : Prop :=
  ∀ (k : ℕ) (n : Fin k → ℕ) (f : ∀ i, Kernel (n i)),
    (∀ i x, ¬positiveTimes x → f i x = 0) →
    let q := ∑ i, ∑ j, reflectedPair S (f i) (f j)
    q.im = 0 ∧ 0 ≤ q.re

def smeared (S : Moments) {n : ℕ} (f : Kernel n) := ∫ x, f x * (S n x : ℂ)

def separatedPair (S : Moments) {n m : ℕ} (f : Kernel n) (g : Kernel m) (a : R3) :=
  ∫ xy : (Fin n → R3) × (Fin m → R3),
    f xy.1 * g xy.2 * (S (n+m) (Fin.append xy.1 (fun i => xy.2 i + a)) : ℂ)

def E4 (S : Moments) : Prop :=
  ∀ (n m : ℕ) (f : Kernel n) (g : Kernel m),
    Tendsto (separatedPair S f g) (cocompact R3) (𝓝 (smeared S f * smeared S g))

def OffDiagonalAnalytic (S : Moments) :=
  ∀ (n : ℕ), AnalyticOnNhd ℝ (S n) (Conf (Fin n) R3)

def OS (ν : Law) (S : Moments) :=
  (∀ x, S 0 x = 1) ∧ TemperedMoments S ∧ Growth ν ∧ E1 S ∧ E2 S ∧ E3 S ∧ E4 S

end
end ConformalQFT
