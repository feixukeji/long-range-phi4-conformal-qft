import ConformalPhi4.WardSourceJet
import ConformalPhi4.BMSGaussianSymmetry

/-! 引理 9.4 中同奇偶部分只看到归一化高斯指数的偶部。 -/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
namespace ConformalPhi4.BMS
open Flow Flow.FC Source Tiling JetN
noncomputable section

variable {K₁ K₀ Kv CL A κ κ' c γ G e gbar p : ℝ} {σ L : ℕ} {hσ : 2 ≤ σ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D} {Z : Finset Blk} {j : E3 → ℝ}

namespace FluctuationLaw

theorem neg_invariant (M : FluctuationLaw D) : M.P.map (fun ζ => -ζ) = M.P := by
  have hm : Measurable (fun ζ : Sm => -ζ) := measurable_neg
  have hg : IsGaussianProcess (fun (x : E3) (φ : Sm) => (φ : E3 → ℝ) x)
      (M.P.map (fun ζ => -ζ)) := by
    refine ⟨fun I => ⟨?_⟩⟩
    have hev : Measurable (fun φ : Sm => I.restrict (φ : E3 → ℝ)) :=
      measurable_pi_lambda _ fun x => ev_meas_at x
    rw [Measure.map_map hev hm]
    have h := ((M.gaussian.smul (fun _ => -1)).hasGaussianLaw I).isGaussian_map
    simp only [neg_one_smul] at h
    exact h
  refine centeredGaussianSm_ext hg M.gaussian (fun x => ?_) M.centered (fun x y => ?_)
  · rw [integral_map hm.aemeasurable (ev_meas_at x).aestronglyMeasurable]
    change (∫ ζ, -(ζ : E3 → ℝ) x ∂M.P) = 0
    rw [integral_neg,M.centered,neg_zero]
  · have hm' : Measurable fun φ : Sm => (φ : E3 → ℝ) x * (φ : E3 → ℝ) y :=
      (ev_meas_at x).mul (ev_meas_at y)
    rw [integral_map hm.aemeasurable hm'.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun ζ => neg_mul_neg _ _)

theorem smearSource_measurable (hj : Ward1.BC j) : Measurable (smearSource j) := by
  have h : Measurable (fun q : Sm × E3 => j q.2 * (q.1 : E3 → ℝ) q.2) :=
    (hj.meas.comp measurable_snd).mul joint_meas
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem err_measurable (M : FluctuationLaw D) (hj : Ward1.BC j) (t : ℝ) :
    Measurable (err M.P (smearSource j) t) := by
  have := smearSource_measurable hj
  unfold err factor
  fun_prop

theorem err_neg (M : FluctuationLaw D) (j : E3 → ℝ) (ζ : Sm) :
    err M.P (smearSource j) 1 (-ζ) = err M.P (smearSource j) (-1) ζ := by
  have he : smearSource j (-ζ) = -smearSource j ζ := by
    unfold smearSource
    rw [← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun x => mul_neg _ _)
  unfold err factor
  rw [he,one_mul,neg_one_mul,neg_sq]

/-- 差权平均，t 为外源的倍数。 -/
def changeSource (M : FluctuationLaw D) (j : E3 → ℝ) (K : Activity σ hσ Z)
    (t : ℝ) (φ : Field σ hσ Z) : ℂ :=
  ∫ ζ, (err M.P (smearSource j) t ζ : ℂ) * K (restrictSmooth σ hσ Z ζ + φ) ∂M.P

theorem changeSource_neg (M : FluctuationLaw D) (hj : Ward1.BC j)
    (K : Activity σ hσ Z) {s : ℂ} (hs : ∀ ψ, s * K (-ψ) = K ψ) (φ : Field σ hσ Z) :
    s * M.changeSource j K 1 (-φ) = M.changeSource j K (-1) φ := by
  let F := fun ζ : Sm => (err M.P (smearSource j) 1 ζ : ℂ) * K (restrictSmooth σ hσ Z ζ + -φ)
  have hm : Measurable F := (Complex.continuous_ofReal.measurable.comp
    (M.err_measurable hj 1)).mul (K.shift_measurable _)
  have h : (∫ ζ, F ζ ∂M.P) = ∫ ζ, F (-ζ) ∂M.P := by
    rw [← integral_map (show Measurable (fun ζ : Sm => -ζ) from measurable_neg).aemeasurable hm.aestronglyMeasurable,M.neg_invariant]
  unfold changeSource
  rw [h, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  simp only [F,M.err_neg,map_neg,← neg_add]
  rw [mul_left_comm,hs]

end FluctuationLaw

open FluctuationLaw
variable (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
  {i : ℕ} (hz : ∀ z ∈ Z, z.lev = i) (K : Activity σ hσ Z) {h B : ℝ} (hh : 0 < h)
  (hB : 0 ≤ B) (hK : fieldNorm h (κ/2) K ≤ ENNReal.ofReal B)
include H hz hh hB hK

theorem LocalEstimates.change_integrable (hj : Ward1.BC j) (t : ℝ) (φ : Field σ hσ Z) :
    Integrable (fun ζ => (err M.P (smearSource j) t ζ : ℂ) *
      K (restrictSmooth σ hσ Z ζ + φ)) M.P := by
  have := M.probability
  obtain ⟨hg,h₀,_⟩ := M.smearSource_gaussian hj
  have hm := (Complex.continuous_ofReal.measurable.comp (M.err_measurable hj t)).mul
    (K.shift_measurable φ)
  refine ((H.weighted_reg hz (err_memLp hg h₀ t) φ).1.const_mul B).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun ζ => ?_)
  have h₁ := K.line_bound hh hB hK (restrictSmooth σ hσ Z ζ + φ) 0
    (by rw [map_zero]; exact hh.le) 0
  have h₂ := (norm_le_Jn _ _ _).trans h₁
  simp only [smul_zero,add_zero] at h₂
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)).trans_eq (by ring)

theorem LocalEstimates.same_parity (hj : Ward1.BC j) {s : ℂ} (hs : ∀ ψ, s * K (-ψ) = K ψ)
    (φ : Field σ hσ Z) :
    (M.changeSource j K 1 φ + s * M.changeSource j K 1 (-φ)) / 2 =
      ∫ ζ, (evenErr M.P (smearSource j) ζ : ℂ) * K (restrictSmooth σ hσ Z ζ + φ) ∂M.P := by
  rw [M.changeSource_neg hj K hs]
  unfold changeSource
  rw [← integral_add (H.change_integrable hz K hh hB hK hj 1 φ)
    (H.change_integrable hz K hh hB hK hj (-1) φ), ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  dsimp only [evenErr]
  push_cast
  ring

end
end ConformalPhi4.BMS
