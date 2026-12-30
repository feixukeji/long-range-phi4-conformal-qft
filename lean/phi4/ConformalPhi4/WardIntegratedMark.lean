import ConformalPhi4.WardExtractBounds

/-! The size of the integrated marked input to extraction, in the increased weight. -/
open Finset MeasureTheory
open scoped ENNReal
namespace ConformalPhi4.BMS.StepLine
noncomputable section
open Flow Flow.FC Tiling

variable {σ L : ℕ} {hσ : 2 ≤ σ} {hL : Odd L} {y : Blk}
  {K₁ K₀ Kv CL A κ κ' c γ G e gbar p cL es er η : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D} {u : StepInput σ hσ}
  {K w : ∀ X, Activity σ hσ X} (T : StepLine M hL u K w y)

lemma inserted_cost (p h : ℝ) (q : Option ℝ)
    {b B : ℝ} (hb : 0 < b) (hB : 0 < B) {v : ℝ≥0∞} (hv : v ≠ ⊤)
    (he : ∀ z : ℂ, ENNReal.ofReal ‖z‖ * v ≤ ENNReal.ofReal (b/2) →
      globalCost L 1 p h q (fun X => T.J z X) ≤ ENNReal.ofReal (B*b)) :
    globalCost L 1 p h q (fun X => T.inserted X) ≤ ENNReal.ofReal (4*B)*v := by
  have hx (z : ℂ) (X) (_ : IsPoly L 1 X) (φ : Field σ hσ X) :
      T.J z X φ - T.J 0 X φ = z * T.inserted X φ := by
    rw [T.insert_eq]
    by_cases h : up (L := L) y ∈ X
    · rw [(T.affine z X φ).1 h]; ring
    · obtain ⟨h₁,h₂⟩ := (T.affine z X φ).2 h
      rw [← h₁,← h₂]; ring
  have h : ENNReal.ofReal (b/2) * globalCost L 1 p h q (fun X => T.inserted X) ≤
      ENNReal.ofReal (B*b+B*b)*v := by
    refine scale_from_disks hv ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top fun z hz => ?_
    have h₁ := global_scaled_difference (F := fun X => (T.J z X).toFun)
      (G := fun X => (T.J 0 X).toFun) (V := fun X => (T.inserted X).toFun)
      p h q z (fun X _ => (T.J z X).smooth) (fun X _ => (T.J 0 X).smooth)
        (fun X _ => (T.inserted X).smooth) (hx z)
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    exact h₁.trans (add_le_add (he z hz) (he 0 (by simp)))
  by_contra! hn
  have hr := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr (half_pos hb)).ne'
    ENNReal.ofReal_ne_top hn
  rw [← mul_assoc,← ENNReal.ofReal_mul (half_pos hb).le,
    show b/2*(4*B) = B*b+B*b by ring] at hr
  exact hr.not_ge h

theorem integrated_bounds
    (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
    (S : StepEstimates K₁ K₀ CL A κ κ' c cL es er σ L hσ hL e gbar p η D M)
    (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ') (hc : InCouplingRange A gbar (1/6) u.g u.m)
    (hCL : 0 < CL) (hcL : 0 < cL)
    (hs : SupportedOnPolymers L 0 (fun X => K X))
    (hw : SupportedOnPolymers L 0 (fun X => w X)) :
    let h := activityRadius c gbar
    let t := referenceRadius L e
    let a := stepCost K w L e gbar κ c K₀ CL 0
    globalFieldNorm L 0 0 h κ (fun X => K X) ≠ ⊤ →
    globalZeroNorm L 0 0 t (fun X => K X) ≠ ⊤ →
    globalFieldNorm L 0 0 h κ (fun X => w X) ≠ ⊤ →
    globalZeroNorm L 0 0 t (fun X => w X) ≠ ⊤ →
    (a.1 ≤ ENNReal.ofReal (cL/2) →
      globalFieldNorm L 1 p h κ (fun X => T.inserted X) ≤ ENNReal.ofReal (4*CL) *
        globalFieldNorm L 0 0 h κ (fun X => w X)) ∧
    (a.2 ≤ ENNReal.ofReal (cL/2) →
      globalZeroNorm L 1 p t (fun X => T.inserted X) ≤ ENNReal.ofReal (4*CL) *
        (ENNReal.ofReal K₀ * mixedInput w L h t κ)) := by
  intro h t a hKf hKz hwf hwz
  have hb (z : ℂ) := T.stretch_bounds H S hk ha hc hs hw 1 z hKf hKz hwf hwz
  simp only [T.stretch_one,norm_one,ENNReal.ofReal_one,one_mul] at hb
  have hn : ENNReal.ofReal K₀ * mixedInput w L h t κ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
      ⟨hwz,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hwf⟩)
  have aux {x y : ℝ≥0∞} (hx : x ≤ ENNReal.ofReal (cL/2)) (hy : y ≤ ENNReal.ofReal (cL/2)) :
      x+y ≤ ENNReal.ofReal cL := by
    refine (add_le_add hx hy).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves]
  constructor
  · intro h₀
    refine T.inserted_cost p h (some κ) hcL hCL hwf fun z hz => ?_
    rw [ENNReal.ofReal_mul hCL.le]
    exact ((hb z).1 (aux h₀ hz)).trans (mul_le_mul_of_nonneg_left (aux h₀ hz) zero_le)
  · intro h₀
    refine T.inserted_cost p t none hcL hCL hn fun z hz => ?_
    rw [ENNReal.ofReal_mul hCL.le]
    exact ((hb z).2 (aux h₀ hz)).trans (mul_le_mul_of_nonneg_left (aux h₀ hz) zero_le)

end
end ConformalPhi4.BMS.StepLine
