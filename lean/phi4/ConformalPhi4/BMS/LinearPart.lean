import ConformalPhi4.UV.Order

/-! 附录 A 的线性项。单个余项插入只占据一个细聚合物；
小集投影以普通幂（含常数）扣除，真空归一的高阶贡献另计。 -/
open Finset MeasureTheory
namespace ConformalPhi4.BMS.Order
open Flow Flow.FC Tiling Classical
noncomputable section

variable {σ : ℕ} {hσ : 2 ≤ σ}

def linearPart (L : ℕ) (ho : Odd L) (ε : ℝ) (D : Cov) (P : Measure Sm)
    (u : StepInput σ hσ) (Z : Finset Blk) (φ : Field σ hσ Z) : ℂ :=
  let d := scalingDimension ε
  let ct := (L:ℝ)^(-(2*d)) * D.Cp 0
  let w := fun x : Blk => if hx : up (L := L) x ∈ Z then
    Complex.exp (-potential Set.univ u.g u.m ct (shrinkField ho d (X := {x})
      (fun _ hy => (mem_singleton.mp hy).symm ▸ hx) φ)) else 1
  let a := stepRCoef L ε D P u
  let part := fun X : Finset Blk =>
    if hX : X.image (up (L := L)) = Z then
      (∏ x ∈ kids L Z \ X, w x) *
        averagedR P (restrictSmooth σ hσ X) (u.R X)
          (shrinkField ho d (fun _ hx => hX ▸ mem_image_of_mem _ hx) φ)
    else 0
  if IsPoly L 1 Z then
    (∑ X ∈ (kids L Z).powerset.filter (IsPoly L 0), part X) -
      (∏ x ∈ kids L Z, w x) * ∑ l : Z,
        localExtractR L d Z a (restrictField (singleton_subset_iff.mpr l.property) φ)
  else 0

end
end ConformalPhi4.BMS.Order
