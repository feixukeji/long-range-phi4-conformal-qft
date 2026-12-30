import ConformalPhi4.WardProjectionMatch
import ConformalPhi4.WardPrincipalBound

/-! The polynomial term and the residual have the same full tilde weight
after multiplying by the uncovered potential. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Projection
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 700000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk} {h t κ d s : ℝ}

def tilde (L : ℕ) (e : ℝ) (D : Cov) (g m : ℂ) (φ : Field σ hσ X) :=
  potential Set.univ g m (ctAt L e D) φ

def coarse (L : ℕ) (e : ℝ) (D : Cov) (g m : ℂ) (φ : Field σ hσ Z) :=
  potential Set.univ (((L:ℝ)^e : ℝ) * g) (((L:ℝ)^((3+e)/2) : ℝ) * m) (D.Cp 0) φ

def coefficient (L : ℕ) (e : ℝ) (D : Cov) (μ : Measure Sm) (g m : ℂ)
    (w : Activity σ hσ X) := matchZero (meanMark μ w) (tilde L e D g m)

def piece (ho : Odd L) (e : ℝ) (D : Cov) (μ : Measure Sm) (g m : ℂ)
    (w : ∀ X, Activity σ hσ X) (Z X : Finset Blk) (φ : Field σ hσ Z) :=
  principalTerm ho e D μ g m w Z X φ -
    if X.card ≤ 8 then coefficient L e D μ g m (w X) * Complex.exp (-coarse L e D g m φ) else 0

lemma cells_product (g m : ℂ) (c : ℝ) (φ : Field σ hσ X) :
    (∏ l ∈ X, singleWeight g m c l φ) = Complex.exp (-potential Set.univ g m c φ) := by
  rw [← sum_cells,← sum_neg_distrib,Complex.exp_sum]
  refine prod_congr rfl fun l hl => ?_
  rw [singleWeight,dif_pos hl,dif_pos hl]

theorem tilde_join (ho : Odd L) (hz : IsPoly L 1 Z)
    (hu : ∀ x ∈ X, up (L := L) x ∈ Z) (e : ℝ) (D : Cov) (g m : ℂ) (φ : Field σ hσ Z) :
    Complex.exp (-tilde L e D g m (shrinkField ho (scalingDimension e) hu φ)) *
      uncovered L e D g m X φ = Complex.exp (-coarse L e D g m φ) := by
  have hx : X ⊆ kids L Z := fun x h => (mem_kids ho (i := 0) hz.2).mpr (hu _ h)
  let ψ := shrinkField ho (scalingDimension e) (X := kids L Z)
    (fun _ h => (mem_kids ho (i := 0) hz.2).mp h) φ
  have hm (l) (hl : l ∈ X) : singleWeight g m (ctAt L e D) l
      (shrinkField ho (scalingDimension e) hu φ) = singleWeight g m (ctAt L e D) l ψ := by
    rw [singleWeight,singleWeight,dif_pos hl,dif_pos (hx hl)]
    rfl
  have hs := uncovered_eq ho e D g m hz.2 (empty_subset _) φ
  have hu' : scaledRegion L ∅ = ∅ := by simp [scaledRegion]
  simp only [Finset.sdiff_empty,uncovered,hu',Set.sdiff_empty,potential_full] at hs
  rw [tilde,← cells_product,prod_congr (rfl : X=X) hm,← uncovered_eq ho e D g m hz.2 hx,mul_comm]
  exact (prod_sdiff hx (f := fun l => singleWeight g m (ctAt L e D) l ψ)).trans hs

theorem piece_small (ho : Odd L) (hz : IsPoly L 1 Z)
    (hu : ∀ x ∈ X, up (L := L) x ∈ Z) (h8 : X.card ≤ 8)
    (e : ℝ) (D : Cov) (μ : Measure Sm) (g m : ℂ) (w : ∀ X, Activity σ hσ X) :
    piece ho e D μ g m w Z X = fun φ =>
      residual (meanMark μ (w X)) (tilde L e D g m)
        (shrinkField ho (scalingDimension e) hu φ) * uncovered L e D g m X φ := by
  funext φ
  rw [piece,if_pos h8,principalTerm,dif_pos hu,residual,sub_mul,mul_assoc,tilde_join ho hz hu]
  rfl

lemma piece_large (ho : Odd L) (h8 : 9 ≤ X.card)
    (e : ℝ) (D : Cov) (μ : Measure Sm) (g m : ℂ) (w : ∀ X, Activity σ hσ X) (Z) :
    piece ho e D μ g m w Z X = principalTerm ho e D μ g m w Z X := by
  funext φ; rw [piece,if_neg (by omega : ¬ X.card ≤ 8),sub_zero]

end
end ConformalPhi4.BMS.Projection
