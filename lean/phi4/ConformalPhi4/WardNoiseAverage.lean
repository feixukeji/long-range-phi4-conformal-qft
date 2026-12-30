import ConformalPhi4.WardNoiseReg
import ConformalPhi4.WardProjectionTaylor

/-! Take complete mixed jets of a weighted product before dilation.
The reference jet has an independent pointwise majorant at zero. -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Joint
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 900000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {y : Blk} {X Y Z : Finset Blk} {p : ℝ}
local notation "V" => Field σ hσ X
local notation "R" => restrictSmooth σ hσ X
variable {K₁ K₀ Kv CL A κ κ' c γ G e gbar : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D}
  (H : LocalEstimates K₁ K₀ Kv CL A (2*κ) (2*κ') c γ G σ L hσ e gbar p D M)
  (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ') (hh : 0 < activityRadius c gbar)
  (hx : ∀ x ∈ X, x.lev = 0)
  {r : Sm → ℝ} {b : ℝ} (hr : Noise M.P r b)

def average (μ : Measure Sm) (r : Sm → ℝ) (F : Kernel σ hσ X) (φ : V) :=
  ∫ ζ, (r ζ:ℂ) * F (R ζ) φ ∂μ

variable {a : ℝ≥0∞} {F : Kernel σ hσ X}
  (hF : Bound (activityRadius c gbar) κ (fluctuationStrength L e κ') F a)

include H hk ha hh hx hr hF in
theorem weighted_regular :
    (∀ φ, Integrable (fun ζ => (r ζ:ℂ) * F (R ζ) φ) M.P) ∧ Regular (average M.P r F) := by
  obtain ⟨_,hc,hc'⟩ := hF.crude
  obtain ⟨K,hK,hD,_⟩ := weighted_dom hk hh hr.meas (hr.local H hk ha hx)
    F hF.smooth hF.regular hc hc'
  have hα : 0 ≤ fluctuationStrength L e (2*κ') := by rw [strength_double]; positivity
  have ht := H.traceBound (by positivity) hx hα
  have he : average M.P r F = fun φ => ∫ ζ, K ζ φ ∂M.P := by funext; simp only [average,hK]
  rw [he]
  refine ⟨fun φ => ?_,⟨hD.average ht,rfl⟩⟩
  simp only [← hK]
  exact hD.integrable _

include H hk ha hh hx hr hF in
theorem weighted_jet {t : ℝ} (φ : V) {B : ℝ≥0∞} (hb : B ≠ ⊤)
    (ht : ∀ ζ, fieldJet t (F ζ) φ ≤ B * ENNReal.ofReal (jointReg κ (fluctuationStrength L e κ') ζ φ)) :
    fieldJet t (average M.P r F) φ ≤
      ENNReal.ofReal b * (2^X.card * B * ENNReal.ofReal (largeReg (3*κ) φ)) := by
  obtain ⟨_,hc,hc'⟩ := hF.crude
  obtain ⟨K,hK,hD,hJ⟩ := weighted_dom hk hh hr.meas (hr.local H hk ha hx)
    F hF.smooth hF.regular hc hc'
  have hα : 0 ≤ fluctuationStrength L e (2*κ') := by rw [strength_double]; positivity
  have hX := H.traceBound (by positivity) hx hα
  have he : average M.P r F = fun φ => ∫ ζ, K ζ φ ∂M.P := by funext; simp only [average,hK]
  rw [he]
  let U := fun ζ => jointReg κ (fluctuationStrength L e κ') (R ζ) φ
  have hu (ζ) : 0 ≤ U ζ := by unfold U jointReg fluctReg largeReg; positivity
  obtain ⟨hi,hl⟩ := hr.joint H hx φ
  refine (hD.average_jet_le hX t φ (hi.const_mul B.toReal)
    (fun ζ => mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (abs_nonneg _) (hu ζ))) ?_).trans ?_
  · intro ζ
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hb,
      ENNReal.ofReal_mul (abs_nonneg _),mul_left_comm]
    exact (hJ _ _ _).trans (mul_le_mul_of_nonneg_left (ht _) zero_le)
  · rw [integral_const_mul,ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hb]
    refine (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hl) zero_le).trans_eq ?_
    rw [ENNReal.ofReal_mul hr.nn,ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]
    ac_rfl

include H hk ha hh hx hr hF in
theorem weighted_field (φ : V) :
    fieldJet (activityRadius c gbar) (average M.P r F) φ ≤
      ENNReal.ofReal b * (2^X.card * a * ENNReal.ofReal (largeReg (3*κ) φ)) :=
  weighted_jet H hk ha hh hx hr hF φ hF.finite (fun ζ => hF.jet ζ φ)

include H hk ha hh hx hr hF in
theorem weighted_zero {t : ℝ} {B : ℝ≥0∞} (hb : B ≠ ⊤)
    (ht : ∀ ζ, zeroFieldNorm t (F ζ) ≤ B *
      ENNReal.ofReal (jointReg κ (fluctuationStrength L e κ') ζ 0)) :
    zeroFieldNorm t (average M.P r F) ≤ ENNReal.ofReal b * (2^X.card * B) := by
  have h := weighted_jet H hk ha hh hx hr hF 0 hb (t := t) ht
  rw [Projection.zero_reg,ENNReal.ofReal_one,mul_one] at h
  exact h

end
end ConformalPhi4.BMS.Joint
