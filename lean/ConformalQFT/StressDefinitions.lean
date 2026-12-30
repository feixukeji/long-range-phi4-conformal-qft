import ConformalQFT.RadialDefinitions

/-! The translation flux test in §3.6. Only the mixed three-point function
at separated points is used. The positivity bound is the two-by-two
minor with one tensor insertion and a sum of scalar pairs. -/
open MeasureTheory Set
open scoped InnerProductSpace
namespace ConformalQFT.Stress
open ConformalPhi4 Radial
noncomputable section

abbrev Mixed := R3 → R3 → Fin 3 → Fin 3 → ℝ
def separated (x y : R3) := x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y
def axis (i : Fin 3) : R3 := EuclideanSpace.single i 1

def TensorLaw (Δ : ℝ) (T : Mixed) : Prop :=
  ∀ x y, separated x y →
    (∀ i j, T x y i j = T x y j i) ∧ (∑ i, T x y i i) = 0 ∧
    (∀ r > (0:ℝ), ∀ i j, T (r • x) (r • y) i j = r^(-3-2*Δ) * T x y i j) ∧
    ∀ A, octahedral A → ∀ i j k l a b, A (axis i) = a • axis k → A (axis j) = b • axis l →
      a * b * T (A x) (A y) k l = T x y i j

def reflected (Δ : ℝ) (T : Mixed) (x : Tuple) (i j : Fin 3) : ℝ :=
  if hn : x.n = 2 then
    (∏ k, ‖x.x k‖^(-2*Δ)) *
      T (J (x.x (Fin.cast hn.symm 0))) (J (x.x (Fin.cast hn.symm 1))) i j
  else 0

def PositiveMixed (Δ : ℝ) (S : Moments) (T : Mixed) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (p : Fin n → Tuple), (∀ i, (p i).n = 2) →
    ∀ (a : Fin n → ℝ) (i j : Fin 3),
      (∑ k, a k * reflected Δ T (p k) i j)^2 ≤
        C * ∑ k, ∑ l, a k * a l * kernel Δ S (p k) (p l)

abbrev Sphere := Metric.sphere (0:R3) 1
def flux (T : Mixed) (x y : R3) (r : ℝ) (j : Fin 3) :=
  r^2 * ∫ u : Sphere, ∑ i, u.val i * T (-(r • u.val)) (y - x - r • u.val) i j
    ∂(volume : Measure R3).toSphere

def TranslationWard (S : Moments) (T : Mixed) : Prop :=
  ∀ x y : R3, ∀ r ∈ Ioo 0 ‖x-y‖, ∀ j : Fin 3,
    HasDerivAt (fun t : ℝ => S 2 ![x + t • axis j,y]) (-flux T x y r j) 0

def Excluded (Δ : ℝ) (S : Moments) : Prop :=
  ¬ ∃ T : Mixed, TensorLaw Δ T ∧ PositiveMixed Δ S T ∧ TranslationWard S T

end
end ConformalQFT.Stress
