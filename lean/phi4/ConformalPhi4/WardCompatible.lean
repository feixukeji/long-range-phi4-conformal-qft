import ConformalPhi4.WardMarkedAverage
import ConformalPhi4.BMSInsertionRegion

/-! §3.1 and B9. Integrate the compatible products, keeping the source weight. -/

open Finset MeasureTheory Filter
open scoped ENNReal
namespace ConformalPhi4.BMS
noncomputable section
open Flow Flow.FC Tiling Polymer Reblock Classical

variable {σ L : ℕ} {hσ : 2 ≤ σ} {Y : Finset Blk}
  {K₁ K₀ Kv CL A κ κ' c γ G e gbar p : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D}
  {g m : ℂ}

def singleWeight (g m : ℂ) (v : ℝ) (l : Blk) (φ : Field σ hσ Y) :=
  if h : l ∈ Y then
    Complex.exp (-potential Set.univ g m v (restrictField (singleton_subset_iff.mpr h) φ))
  else 1

theorem singleWeight_regular (g m : ℂ) (v : ℝ) {l : Blk} (hl : l ∈ Y)
    (B : TraceBound σ hσ {l}) :
    Regular (fun φ : Field σ hσ Y => singleWeight g m v l φ) := by
  simp only [singleWeight,dif_pos hl]
  exact ((B.potential_regular MeasurableSet.univ _ _ _).restrict _).neg.exp

namespace LocalEstimates
variable (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
  (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ')
  (hg : 0 < gbar) (hc : InCouplingRange A gbar (1/6) g m)
  (hy : ∀ y ∈ Y, y.lev = 0)

include H hk ha hg hc hy

theorem singleWeight_bound (l : Blk) (hl : l ∈ Y) :
    ∃ b : ℝ≥0∞, b ≠ ⊤ ∧ ∀ φ : Field σ hσ Y,
      fieldJet (activityRadius c gbar)
        (fun ψ => singleWeight g m ((D.C : E3 → ℝ) 0) l ψ) φ ≤ b := by
  have h₀ : ∀ z ∈ ({l} : Finset Blk), z.lev = 0 := by simpa using hy l hl
  have ht := H.traceBound hk h₀ ha
  have hS := (H.stability {l} 0 h₀ (blockRegion {l}) (region_meas _) (Set.Subset.refl _) g m hc).1
  rw [potential_full] at hS
  refine ⟨ENNReal.ofReal (2 ^ positiveBlocks {l} (blockRegion {l})),ENNReal.ofReal_ne_top,fun φ => ?_⟩
  simp only [singleWeight,dif_pos hl]
  let x := restrictField (singleton_subset_iff.mpr hl) φ
  refine (fieldJet_restrict_le (ht.potential_regular MeasurableSet.univ g m
    ((D.C:E3 → ℝ) 0)).neg.exp _ _ φ).trans ((hS x).1.trans (ENNReal.ofReal_le_ofReal ?_))
  have hq : 0 ≤ quarticOn (blockRegion {l}) x :=
    sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) hq))


set_option maxHeartbeats 800000 in
theorem compatible_regular (hh : 0 < activityRadius c gbar)
    (K : ∀ X, Activity σ hσ X)
    (hK : ∀ X ⊆ Y, fieldNorm (activityRadius c gbar) κ (K X) ≠ ⊤)
    {r : Sm → ℝ} (hm : Measurable r)
    (hr : Integrable (fun ζ => |r ζ| * largeReg (2*κ) (restrictSmooth σ hσ Y ζ)) M.P)
    {C : Finset (Finset Blk ⊕ Blk)} (hu : occ C ⊆ Y) (hL : 0 < L) (ho : Ok (Tch L) C)
    (ct : ℝ) :
    RegularIntegral M.P (fun (φ : Field σ hσ Y) ζ =>
      let ψ := restrictSmooth σ hσ Y ζ + φ
      (r ζ : ℂ) * (∏ X ∈ C.toLeft, readSub K X ψ) *
        ∏ l ∈ C.toRight, (singleWeight g m ((D.C : E3 → ℝ) 0) l ψ - singleWeight g m ct l φ)) := by
  have hd : (↑C.toLeft : Set (Finset Blk)).PairwiseDisjoint id := by
    intro X hx W hw hne
    exact disjoint_left.mpr fun l hl hl' => ho.1 X hx W hw hne l hl l hl' (tch_refl hL l)
  have hu' : U C.toLeft ⊆ Y := Subset.trans subset_union_left hu
  have hl (l) (h : l ∈ C.toRight) : l ∈ Y := hu (mem_union_right _ h)
  have ht (l) (h : l ∈ C.toRight) : TraceBound σ hσ {l} :=
    H.traceBound hk (i := 0) (by simpa using hy l (hl l h)) ha
  refine shifted_product (H.traceBound hk hy ha) hk hh hm hr C.toRight
    (b := fun l φ => singleWeight g m ((D.C:E3 → ℝ) 0) l φ) (c := fun l φ => singleWeight g m ct l φ)
    (f := fun y => ∏ X ∈ C.toLeft, readSub K X y)
    (fun l h => singleWeight_regular _ _ _ (hl l h) (ht l h))
    (fun l h => singleWeight_regular _ _ _ (hl l h) (ht l h))
    (fun l h => H.singleWeight_bound hk ha hg hc hy l (hl l h))
    (Regular.prod C.toLeft (fun X _ => readSub_regular K X Y)) ?_
  refine ne_top_of_le_ne_top ?_ (fieldNorm_disjoint K hh.le hk _ hd hu')
  exact ENNReal.prod_ne_top fun X hx => hK X (fun x h => hu' (mem_U.mpr ⟨X,hx,h⟩))

end LocalEstimates
end
end ConformalPhi4.BMS
