import ConformalPhi4.BMSRemainderSpace
import ConformalPhi4.BMSFieldMeasurable

/-! 引理 9.3 的双场输入。平移不改变方向导数，零外场界用 B6(i)。 -/

open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.BMS

open Flow Flow.FC Tiling
noncomputable section

variable {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}

def Activity.shift (K : Activity σ hσ X) (ζ : Field σ hσ X) : Activity σ hσ X where
  toFun φ := K (ζ + φ)
  smooth := K.smooth.comp (contDiff_const.add contDiff_id)
  finiteSharp j hj φ := by
    rw [iteratedFDeriv_comp_add_left]
    exact K.finiteSharp j hj _
  continuousSharp j hj φ := by
    simp only [iteratedFDeriv_comp_add_left]
    exact (K.continuousSharp j hj (ζ + φ)).comp (continuous_const.add continuous_id).continuousAt

theorem Activity.shift_measurable (K : Activity σ hσ X) (φ : Field σ hσ X) :
    Measurable fun ζ => K.shift (restrictSmooth σ hσ X ζ) φ := by
  have he : (fun ζ => K.shift (restrictSmooth σ hσ X ζ) φ) =
      (fun ζ => K.shift φ (restrictSmooth σ hσ X ζ)) := by
    funext ζ; simp only [Activity.shift, add_comm φ]
  rw [he]; exact activity_restrictSmooth_measurable (K.shift φ)

theorem fieldJet_shift (h : ℝ) (K : Activity σ hσ X) (ζ φ : Field σ hσ X) :
    fieldJet h (K.shift ζ) φ = fieldJet h K (ζ + φ) := by
  simp only [fieldJet, activityJet, Activity.shift, iteratedFDeriv_comp_add_left]

theorem jointNorm_shift (h : ℝ) {κ α : ℝ} (hk : 0 ≤ κ) (ha : 0 ≤ α) (K : Activity σ hσ X) :
    jointNorm h κ α (fun ζ => K.shift ζ) ≤ fieldNorm h κ K := by
  have hreg (φ : Field σ hσ X) : 1 ≤ largeReg κ φ := by
    refine Real.one_le_exp (mul_nonneg hk (sum_nonneg fun x _ => sum_nonneg fun a _ => ?_))
    split <;> first | exact le_rfl | exact sq_nonneg _
  have hfl (ζ : Field σ hσ X) : 1 ≤ fluctReg κ α ζ :=
    one_le_mul_of_one_le_of_one_le (hreg ζ)
      (Real.one_le_exp (mul_nonneg ha (sum_nonneg fun _ _ => sq_nonneg _)))
  refine iSup_le fun ζ => iSup_le fun φ => ?_
  have hg : largeReg κ (ζ + φ) ≤ jointReg κ α ζ φ :=
    (le_mul_of_one_le_right (zero_le_one.trans (hreg _)) (hreg φ)).trans
      (le_mul_of_one_le_right (zero_le_one.trans (one_le_mul_of_one_le_of_one_le (hreg _) (hreg φ))) (hfl ζ))
  have hp : 0 < jointReg κ α ζ φ := zero_lt_one.trans_le ((hreg _).trans hg)
  rw [fieldJet_shift]
  exact (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mpr
    ((fieldJet_le_fieldNorm_mul h κ K _).trans
      (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hg) zero_le))

variable {K₁ K₀ Kv CL A κ κ' c γ G e gbar p : ℝ} {L i : ℕ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D}

theorem LocalEstimates.fluctNorm_shift
    (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
    (hX : IsPoly L i X) (K : Activity σ hσ X)
    (hK : fieldNorm (activityRadius c gbar) κ K ≠ ⊤)
    (hK' : zeroFieldNorm (referenceRadius L e) K ≠ ⊤) :
    let h := activityRadius c gbar
    let t := referenceRadius L e
    fluctNorm t κ (fluctuationStrength L e κ') (fun ζ => K.shift ζ) ≤
      ENNReal.ofReal K₀ * (zeroFieldNorm t K + ENNReal.ofReal ((t/h)^9) * fieldNorm h κ K) := by
  have ht := (H.taylorFluctuation i X hX K
    (ENNReal.add_ne_top.mpr ⟨hK', ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK⟩)).2.2.1
  dsimp only
  refine iSup_le fun ζ => ?_
  let r := fluctReg κ (fluctuationStrength L e κ') ζ
  have hr : 0 < r := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  rw [zeroFieldNorm, fieldJet_shift, add_zero]
  apply (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top).mpr
  refine (ht ζ).trans_eq ?_
  rw [ENNReal.ofReal_mul' hr.le, mul_right_comm]

theorem LocalEstimates.polymer_shift
    (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
    (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ')
    (K : ∀ X, Activity σ hσ X)
    (hK : ∀ X, IsPoly L i X → fieldNorm (activityRadius c gbar) κ (K X) ≠ ⊤)
    (hK' : ∀ X, IsPoly L i X → zeroFieldNorm (referenceRadius L e) (K X) ≠ ⊤) :
    let h := activityRadius c gbar
    let t := referenceRadius L e
    let α := fluctuationStrength L e κ'
    polymerNorm L i 0 (fun X => jointNorm h κ α (fun ζ => (K X).shift ζ)) ≤
        globalFieldNorm L i 0 h κ (fun X => K X) ∧
    polymerNorm L i 0 (fun X => fluctNorm t κ α (fun ζ => (K X).shift ζ)) ≤
        ENNReal.ofReal K₀ * (globalZeroNorm L i 0 t (fun X => K X) +
          ENNReal.ofReal ((t/h)^9) * globalFieldNorm L i 0 h κ (fun X => K X)) := by
  dsimp only
  refine ⟨polymerNorm_mono_poly fun X _ => jointNorm_shift _ hk ha (K X), ?_⟩
  let a := fun X => zeroFieldNorm (referenceRadius L e) (K X)
  let b := fun X => fieldNorm (activityRadius c gbar) κ (K X)
  let t := ENNReal.ofReal ((referenceRadius L e / activityRadius c gbar)^9)
  refine le_trans (b := polymerNorm L i 0 (fun X => ENNReal.ofReal K₀ * (a X + t * b X)))
    (polymerNorm_mono_poly fun X hx => H.fluctNorm_shift hx (K X) (hK X hx) (hK' X hx)) ?_
  rw [polymerNorm_mul]
  refine mul_le_mul_of_nonneg_left ((polymerNorm_add_le L i 0 a (fun X => t*b X)).trans_eq ?_) zero_le
  rw [polymerNorm_mul]
  rfl

end
end ConformalPhi4.BMS
