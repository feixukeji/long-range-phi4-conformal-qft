import ConformalPhi4.WardMovingRate

/-! Recover the point term of the noncentral odd row on its actual
coarse cover. No assumption that the cover has one element. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.BMS.Projection
noncomputable section
open Flow Flow.FC Tiling Classical Spatial
set_option maxHeartbeats 1300000
variable {σ L : ℕ} {hσ : 2 ≤ σ} {X Y Z : Finset Blk} {y : Blk} {z : E3}
  (v : ∀ l : Blk, Field σ hσ {l} → ℂ) (hz : z ∈ cube y.pos)
  (ho : Odd L) (e : ℝ) (D : Cov) (μ : Measure Sm) (g m : ℂ)
  (w : ∀ X, Activity σ hσ X)

def pointCell (y : Blk) (z : E3) (v : ∀ l : Blk, Field σ hσ {l} → ℂ)
    (l : Blk) (φ : Field σ hσ {l}) : ℂ :=
  if l = y then (Wick.evaluate (Wick.anchor l) z φ : ℂ) * v l φ else v l φ

lemma pointCell_eq (y : Blk) (z : E3) (φ : Field σ hσ {y}) :
    pointCell y z v y φ = (Wick.evaluate (Wick.anchor y) z φ : ℂ) * v y φ :=
  if_pos rfl

lemma pointCell_off {l : Blk} (hl : l ≠ y) (z : E3) : pointCell y z v l = v l :=
  funext fun _ => if_neg hl

include hz in
lemma pointCell_product (hy : y ∈ Y) (φ : Field σ hσ Y) :
    (∏ l ∈ Y, BMS.Unit.cell (pointCell y z v) φ l) =
      (Wick.evaluate ⟨y,hy⟩ z φ:ℂ) * ∏ l ∈ Y, BMS.Unit.cell v φ l := by
  have he : BMS.Unit.cell (pointCell y z v) φ y =
      (Wick.evaluate ⟨y,hy⟩ z φ:ℂ) * BMS.Unit.cell v φ y := by
    rw [BMS.Unit.cell,BMS.Unit.cell,dif_pos hy,dif_pos hy,pointCell_eq,Wick.evaluate,
      trace_restrictField _ _ _ _ hz]
    rfl
  rw [← mul_prod_erase Y _ hy,he,← mul_prod_erase Y (BMS.Unit.cell v φ) hy,mul_assoc]
  refine congrArg (_ * ·) (congrArg (_ * ·) (prod_congr rfl fun l hl => ?_))
  rw [BMS.Unit.cell,BMS.Unit.cell]
  simp only [pointCell_off v (mem_erase.mp hl).1]

lemma monomial_piece (hy : y ∈ X) (h8 : X.card ≤ 8)
    (hu : ∀ a ∈ X, up (L := L) a ∈ Z) (φ : Field σ hσ Z) :
    removed ho e D g m (oddPolynomial L e D μ g m y z hz false w) Z X φ =
      firstCoef (meanMark μ (w X)) (tilde L e D g m) *
        (((L:ℝ)^(-scalingDimension e)) * Wick.evaluate (parent hu ⟨y,hy⟩) ((L:ℝ)⁻¹ • z) φ : ℝ) *
          Complex.exp (-coarse L e D g m φ) := by
  rw [removed,if_pos h8,dif_pos hu,oddPolynomial,dif_pos hy]
  simp only [Bool.false_eq_true,if_false,point,map_smul,Complex.real_smul]
  have he : atPoint ⟨y,hy⟩ (zeroIndex 2) z hz (shrinkField ho (scalingDimension e) hu φ) =
      ((L:ℝ)^(-scalingDimension e)) * Wick.evaluate (parent hu ⟨y,hy⟩) ((L:ℝ)⁻¹ • z) φ :=
    shrink_value ho hu _ φ _ hz
  rw [he,firstCoef]
  ring

include ho in
lemma small_fibre (hy : y.lev = 0) (hz : IsPoly L 1 Z) :
    (legalFibre L y Z).filter (fun X => X.card ≤ 8) =
      (Flow.sm L y).filter (fun X => Volume.cover L X = Z) := by
  ext X
  rw [mem_filter,legalFibre,mem_filter,markFibre,mem_filter,mem_powerset,mem_filter,
    mem_sm_iff ho.pos,hy]
  refine ⟨fun ⟨⟨⟨_,h₁,h₂⟩,h₃⟩,h₄⟩ => ⟨⟨h₃,h₄,h₁⟩,h₂⟩,?_⟩
  rintro ⟨⟨h₁,h₂,h₃⟩,h₄⟩
  refine ⟨⟨⟨?_,h₃,h₄⟩,h₁⟩,h₂⟩
  intro a ha
  exact (mem_kids ho (i := 0) hz.2).mpr (by rw [← h₄]; exact mem_image_of_mem _ ha)

end
end ConformalPhi4.BMS.Projection
