import ConformalPhi4.BMS.LinearPart
import ConformalPhi4.WardCanonicalFluct

/-! 附录 A 的辅助复参数。零余项和一般余项使用同一分块、同一抽取公式。
P 的三次系数用 λ=1 处的精确差定义。 -/
open Finset MeasureTheory
open scoped ENNReal
namespace ConformalPhi4.BMS.Order
open Flow Flow.FC Tiling Classical
noncomputable section
variable {σ : ℕ} {hσ : 2 ≤ σ}

def bareR (u : StepInput σ hσ) : StepInput σ hσ := {u with R := fun _ _ => 0}

namespace Interpolation

def diffV {l : Blk} (g m : ℂ) (b b' : ℝ) (ζ φ : Field σ hσ {l}) :=
  potential Set.univ g m b (ζ+φ) - potential Set.univ g m b' φ

def single {l : Blk} (g m : ℂ) (b b' : ℝ) (z : ℂ) (ζ φ : Field σ hσ {l}) :=
  let p := diffV g 0 b b' ζ φ
  let q := diffV 0 m b b' ζ φ
  let v := Complex.exp (-potential Set.univ g m b' φ)
  let s := v * (-p)
  let t := v * (p^2/2-q)
  z*s + z^2*t + z^3*(localP g m b b' ζ φ - s - t)

def activity (L : ℕ) (ε : ℝ) (D : Cov) (u : StepInput σ hσ)
    (z : ℂ) (X : Finset Blk) (ζ φ : Field σ hσ X) :=
  let b := localQ L 0 u.g D.C u.w (ζ+φ) *
    Complex.exp (-potential Set.univ u.g u.m (ctAt L ε D) φ)
  z^2*b + z^3*(stepInputK L 0 D.C u X (ζ+φ) - b)

def vacuum (L : ℕ) (ε : ℝ) (D : Cov) (P : Measure Sm) (u : StepInput σ hσ)
    (z : ℂ) (W : Finset Blk) (l : Blk) :=
  let gL : ℂ := ((L:ℝ)^ε:ℝ)*u.g
  let b : ℂ := 12*gL^2*(∫ x in cb l, covarianceSection L (scalingDimension ε) D 4 W x : ℝ)
  z^2*b + z^3*(stepF₀ L ε D P u W l - b)

def counter (L : ℕ) (ε : ℝ) (D : Cov) (P : Measure Sm) (u : StepInput σ hσ)
    (z : ℂ) (W : Finset Blk) {l : Blk} (φ : Field σ hσ {l}) :=
  let gL : ℂ := ((L:ℝ)^ε:ℝ)*u.g
  z^2*extractQ L (scalingDimension ε) D gL W φ +
    z^3*localExtractR L (scalingDimension ε) W (stepRCoef L ε D P u) φ

def path (L : ℕ) (ho : Odd L) (ε : ℝ) (D : Cov) (P : Measure Sm)
    (u : StepInput σ hσ) (z : ℂ) (Z : Finset Blk) (φ : Field σ hσ Z) :=
  let Δ := scalingDimension ε
  let b := ctAt L ε D
  let fine := fun x : Blk => up (L := L) x ∈ Z
  let pull := fun x (hx : fine x) => shrinkField ho Δ (X := {x})
    (fun _ hy => (mem_singleton.mp hy).symm ▸ hx) φ
  let w := fun x => if hx : fine x then
    Complex.exp (-potential Set.univ u.g u.m b (pull x hx)) else 1
  let K := fun X (ζ : Sm) => if h : ∀ x ∈ X, fine x then
    activity L ε D u z X (restrictSmooth σ hσ X ζ) (shrinkField ho Δ h φ) else 0
  let p := fun x (ζ : Sm) => if hx : fine x then
    single u.g u.m (D.C 0) b z (restrictSmooth σ hσ {x} ζ) (pull x hx) else 0
  let F := fun W l => if h : l ∈ Z then
    counter L ε D P u z W (restrictField (singleton_subset_iff.mpr h) φ) else 0
  let E := fun l => ∑ W ∈ sm L l, vacuum L ε D P u z W l
  if IsPoly L 1 Z then finiteStep L P (nb Z) w K p F E Z else 0

def second (L : ℕ) (ho : Odd L) (ε : ℝ) (D : Cov) (v : WeightedKernels) (u : StepInput σ hσ)
    (Z : Finset Blk) (φ : Field σ hσ Z) :=
  let gL : ℂ := ((L:ℝ)^ε:ℝ)*u.g
  let mL : ℂ := ((L:ℝ)^((3+ε)/2):ℝ)*u.m
  let w := v + u.w.dilate L (scalingDimension ε) (by exact_mod_cast ho.pos)
  localQ L 1 gL D.Cp w φ * Complex.exp (-potential Set.univ gL mL (D.Cp 0) φ)

end Interpolation
end
end ConformalPhi4.BMS.Order
