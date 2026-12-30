import ConformalPhi4.WardLineBounds

/-! Exact rescaling of the marked coefficient. The radius may be less than one. -/
open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.BMS
noncomputable section
open Flow Flow.FC Tiling

theorem scale_from_disks {a b d M : ℝ≥0∞} (hb : b ≠ ⊤) (hd : d ≠ ⊤) (hm : M ≠ ⊤)
    (h : ∀ z : ℂ, ENNReal.ofReal ‖z‖ * b ≤ d → ENNReal.ofReal ‖z‖ * a ≤ M) :
    d*a ≤ M*b := by
  have H (r : ℝ≥0∞) (hr : r ≠ ⊤) : r*b ≤ d → r*a ≤ M := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hr] using h (r.toReal:ℂ)
  by_cases h₀ : b = 0
  · subst b
    by_cases ha : a = 0
    · simp [ha]
    have he : (⨆ n : ℕ, (n:ℝ≥0∞)) = ⊤ := by
      by_contra hn
      obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt hn
      exact (not_lt_of_ge (le_iSup (fun n : ℕ => (n:ℝ≥0∞)) n)) hn
    have he' : (⨆ n : ℕ, (n:ℝ≥0∞)) * a ≤ M := by
      rw [ENNReal.iSup_mul]
      exact iSup_le fun n => H _ (by simp) (by simp)
    rw [he,ENNReal.top_mul ha] at he'
    exact False.elim (hm (top_unique he'))
  have h₁ := H (d/b) (ENNReal.div_ne_top hd h₀) (ENNReal.div_mul_cancel h₀ hb).le
  have h₂ := mul_le_mul_of_nonneg_right h₁ (zero_le : 0 ≤ b)
  rwa [mul_right_comm,ENNReal.div_mul_cancel h₀ hb] at h₂

variable {σ L : ℕ} {hσ : 2 ≤ σ} {hL : Odd L} {y : Blk}
  {K₁ e : ℝ} {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D} {u : StepInput σ hσ}
  {K w : ∀ X, Activity σ hσ X}

namespace StepLine
variable (T : StepLine M hL u K w y)
include T

private theorem scale_norm (p : ℝ)
    (n : ∀ X : Finset Blk, (Field σ hσ X → ℂ) → ℝ≥0∞)
    (hadd : ∀ X (U V : Activity σ hσ X), n X (U.add V) ≤ n X U + n X V)
    (hsm : ∀ X (z : ℂ) (U : Activity σ hσ X),
      n X (U.smul z) ≤ ENNReal.ofReal ‖z‖ * n X U) (z : ℂ) :
    ENNReal.ofReal ‖z‖ * polymerNorm L 1 p (fun X => n X (T.marked X)) ≤
      polymerNorm L 1 p (fun X => n X (T.output z X)) +
      polymerNorm L 1 p (fun X => n X (T.output 0 X)) := by
  by_cases hz : z = 0
  · simp [hz]
  rw [← polymerNorm_mul]
  refine le_trans (b := polymerNorm L 1 p ((fun X => n X (T.output z X)) +
    (fun X => n X (T.output 0 X)))) (polymerNorm_mono_poly fun X _ => ?_)
    (polymerNorm_add_le _ _ _ _ _)
  obtain ⟨F,hF⟩ := T.regular z X
  obtain ⟨G,hG⟩ := T.regular 0 X
  change F.toFun = T.output z X at hF
  change G.toFun = T.output 0 X at hG
  let P := F.add (G.smul (-1:ℂ))
  have he : T.marked X = (P.smul z⁻¹).toFun := by
    funext x
    change _ = z⁻¹ * (F x + (-1:ℂ)*G x)
    rw [hF,hG,T.output_eq z]; field_simp; ring
  have ht := mul_le_mul_of_nonneg_left (hsm X z⁻¹ P) (zero_le : 0 ≤ ENNReal.ofReal ‖z‖)
  rw [← mul_assoc,norm_inv,← ENNReal.ofReal_mul (norm_nonneg _),
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz),ENNReal.ofReal_one,one_mul] at ht
  have h₀ := hsm X (-1:ℂ) G
  simp only [norm_neg,norm_one,ENNReal.ofReal_one,one_mul] at h₀
  rw [Pi.add_apply,he,← hF,← hG]
  exact ht.trans ((hadd _ F _).trans (add_le_add le_rfl h₀))

theorem scale_star (p t : ℝ) (z : ℂ) :
    ENNReal.ofReal ‖z‖ * globalZeroNorm L 1 p t T.marked ≤
      globalZeroNorm L 1 p t (T.output z) + globalZeroNorm L 1 p t (T.output 0) :=
  T.scale_norm p (fun _ => zeroFieldNorm t) (fun _ U V => fieldJet_add_le U V t 0)
    (fun _ z U => fieldJet_smul_le z U t 0) z

theorem scale_field (p h κ : ℝ) (z : ℂ) :
    ENNReal.ofReal ‖z‖ * globalFieldNorm L 1 p h κ T.marked ≤
      globalFieldNorm L 1 p h κ (T.output z) + globalFieldNorm L 1 p h κ (T.output 0) :=
  T.scale_norm p (fun _ => fieldNorm h κ) (fun _ => fieldNorm_add_le h κ)
    (fun _ => fieldNorm_smul_le h κ) z

end StepLine

def mixedInput (w : ∀ X, Activity σ hσ X) (L : ℕ) (h t κ : ℝ) :=
  globalZeroNorm L 0 0 t (fun X => w X) + ENNReal.ofReal ((t/h)^9) *
    globalFieldNorm L 0 0 h κ (fun X => w X)

theorem stepCost_add (K w : ∀ X, Activity σ hσ X) (L : ℕ) (e gbar κ c K₀ B : ℝ) (z : ℂ) :
    let a := stepCost K w L e gbar κ c K₀ B
    let h := activityRadius c gbar
    let t := referenceRadius L e
    (a z).1 = (a 0).1 + ENNReal.ofReal ‖z‖ * globalFieldNorm L 0 0 h κ (fun X => w X) ∧
    (a z).2 = (a 0).2 + ENNReal.ofReal ‖z‖ * (ENNReal.ofReal K₀ * mixedInput w L h t κ) := by
  simp only [stepCost,lineSize,mixedInput,norm_zero,ENNReal.ofReal_zero,zero_mul,add_zero]
  constructor <;> ring

end
end ConformalPhi4.BMS
