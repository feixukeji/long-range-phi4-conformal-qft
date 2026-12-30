import ConformalPhi4.WardWeightedActivity

/-! §3.1, Lemma 3.1. Source bounds in the full nine-derivative norms, before reblocking. -/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal
namespace ConformalPhi4.BMS
open Flow Flow.FC Tiling FluctuationLaw Source
noncomputable section

variable {σ L i : ℕ} {hσ : 2 ≤ σ} {Z : Finset Blk}
  {K₁ K₀ Kv CL A κ κ' c γ G e gbar p K₃ CL₃ G₃ : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D}
local notation "V" => Field σ hσ Z
local notation "R" => restrictSmooth σ hσ Z

/-- The same representative is used for both bounds. -/
def SourceBounds (a b h₁ κ t₁ : ℝ) (F : V → ℂ) : Prop :=
  (∃ J : Activity σ hσ Z, J.toFun = F) ∧
  fieldNorm h₁ κ F ≤ ENNReal.ofReal a ∧ zeroFieldNorm t₁ F ≤ ENNReal.ofReal b

namespace LocalEstimates

variable (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
  (H' : LocalEstimates K₁ K₃ Kv CL₃ A (κ/2) (κ'/2) c γ G₃ σ L hσ e gbar p D M)
  (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ') (hk₃ : 0 ≤ K₃)
  (hZ : IsPoly L i Z) (K : Activity σ hσ Z) {B T : ℝ} (hh : 0 < (activityRadius c gbar))
  (hB : 0 ≤ B) (hK : fieldNorm (activityRadius c gbar) (κ/2) K ≤ ENNReal.ofReal B)
  (hT : 0 ≤ T) (htK : zeroFieldNorm (referenceRadius L e) K + ENNReal.ofReal (((referenceRadius L e)/(activityRadius c gbar))^9) *
      fieldNorm (activityRadius c gbar) (κ/2) K ≤ ENNReal.ofReal T)

local notation "h" => activityRadius c gbar
local notation "t" => referenceRadius L e

include H H' hk ha hk₃ hZ hh hB hK hT htK
set_option maxHeartbeats 800000 in
theorem weighted_full {r : Sm → ℝ} (hm : Measurable r) (hr : MemLp r 2 M.P)
    {U : ℝ} (hU : Real.sqrt (∫ ζ, (r ζ)^2 ∂M.P) ≤ U) :
    let b := U * Real.sqrt (2 ^ Z.card)
    SourceBounds (B*b) (K₃*T*b) h κ t
      (fun x => ∫ ζ, (r ζ : ℂ) * K (R ζ + x) ∂M.P) := by
  intro b
  have hbp : 0 ≤ b := mul_nonneg ((Real.sqrt_nonneg _).trans hU) (Real.sqrt_nonneg _)
  have hd := H.weighted_dom hk hZ.2 ha K hh hB hK hm hr
  have hq := H.traceBound hk hZ.2 ha
  have he : (fun x => ∫ ζ, (r ζ : ℂ) * K (R ζ + x) ∂M.P) =
      fun x => ∫ ζ, K.weightedShift r ζ x ∂M.P :=
    (funext (H.weightedActivity_apply hk hZ.2 ha K hh hB hK hm hr)).symm
  rw [he]
  refine ⟨⟨hd.average hq,rfl⟩,iSup_le fun x => ?_,?_⟩
  · obtain ⟨hi,hb⟩ := H.weighted_reg hZ.2 hr x
    rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (show 0 < largeReg κ x from Real.exp_pos _)).ne'
      ENNReal.ofReal_ne_top,← ENNReal.ofReal_mul (mul_nonneg hB hbp)]
    refine (hd.average_jet_le hq h x (hi.const_mul B) (fun ζ => by unfold largeReg; positivity)
      (fun ζ => ?_)).trans (ENNReal.ofReal_le_ofReal ?_)
    · have h₁ := (fieldJet_le_fieldNorm_mul h (κ/2) K (R ζ + x)).trans
        (mul_le_mul_of_nonneg_right hK zero_le)
      refine (K.weightedShift_jet r ζ x h).trans ((mul_le_mul_of_nonneg_left h₁ zero_le).trans_eq ?_)
      rw [← ENNReal.ofReal_mul hB,← ENNReal.ofReal_mul (abs_nonneg _)]
      congr 1; ring
    · have hs : Real.sqrt (largeReg (2*κ) x) = largeReg κ x := by
        rw [show largeReg (2*κ) x = (largeReg κ x)^2 by
          unfold largeReg; rw [pow_two,← Real.exp_add]; congr 1; ring]
        exact Real.sqrt_sq (Real.exp_pos _).le
      rw [integral_const_mul,mul_assoc B b]
      rw [Real.sqrt_mul (by positivity),hs,← mul_assoc] at hb
      exact mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hU (Real.sqrt_nonneg _)) (Real.exp_pos _).le)) hB
  · let W := fun ζ => fluctReg (κ/2) (fluctuationStrength L e (κ'/2)) (R ζ)
    obtain ⟨_,hi,_,_,hb,_⟩ := H.regulator Z i hZ.2 0
    have hi' : Integrable (fun ζ => (W ζ)^2) M.P := by simp only [W,fluctReg_half_sq]; exact hi
    have hb' : (∫ ζ, (W ζ)^2 ∂M.P) ≤ 2^Z.card := by simp only [W,fluctReg_half_sq]; exact hb
    have hw (ζ) : 0 ≤ W ζ := by unfold W fluctReg largeReg; positivity
    obtain ⟨hw₁,hw₂⟩ := Source.weighted hr le_rfl hw hi' hb'
    refine (hd.average_jet_le hq t 0 (hw₁.const_mul (K₃*T))
      (fun ζ => mul_nonneg (by positivity) (mul_nonneg (abs_nonneg _) (hw ζ)))
      (fun ζ => ?_)).trans (ENNReal.ofReal_le_ofReal ?_)
    · have h₁ := (H'.taylorFluctuation i Z hZ K
        (ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := T)) htK)).2.2.1 (R ζ)
      have hv : 0 ≤ K₃*W ζ := mul_nonneg hk₃ (hw ζ)
      refine (K.weightedShift_jet r ζ 0 t).trans ?_
      rw [add_zero]
      refine (mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left htK zero_le))
        zero_le).trans_eq ?_
      change ENNReal.ofReal _ * (ENNReal.ofReal (K₃*W ζ) * ENNReal.ofReal T) = _
      rw [← ENNReal.ofReal_mul hv,← ENNReal.ofReal_mul (abs_nonneg _)]
      congr 1; ring
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hw₂.trans
        (mul_le_mul_of_nonneg_right hU (Real.sqrt_nonneg _))) (mul_nonneg hk₃ hT)


/-- Difference of normalized source averages and its parity-preserving projection. -/
theorem source_full {j : E3 → ℝ} (hj : Ward1.BC j) {D₀ : ℝ} (hD : ∫ x, |j x| ≤ D₀) :
    let a := Real.exp (K₁*D₀^2) * K₁
    let θ := ∫ x, |j x|
    let b := Real.sqrt a * θ * Real.sqrt (2 ^ Z.card)
    let b' := a * θ^2 * Real.sqrt (2 ^ Z.card)
    let J := M.changeSource j K 1
    SourceBounds (B*b) (K₃*T*b) h κ t J ∧
    ∀ s : ℂ, (∀ ψ, s * K (-ψ) = K ψ) →
      SourceBounds (B*b') (K₃*T*b') h κ t (fun x => (J x + s * J (-x))/2) := by
  have := M.probability
  intro a θ b b' J
  let X := smearSource j
  have hθ : 0 ≤ θ := integral_nonneg fun _ => abs_nonneg _
  obtain ⟨hg,h₀,hv⟩ := M.smearSource_gaussian hj
  have hp := ((abs_nonneg _).trans (M.kernel_bound 0 0)).trans D.gammaOrigin
  have hv' : Var[X;M.P] ≤ K₁*θ^2 := hv.trans
    (mul_le_mul_of_nonneg_right D.gammaOrigin (sq_nonneg _))
  have hvD := hv'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθ hD 2) hp)
  have h₁ : Real.exp (K₁*D₀^2) * Var[X;M.P] ≤ a * θ^2 := by
    unfold a
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hv' (Real.exp_pos _).le
  have hap : 0 ≤ a := mul_nonneg (Real.exp_pos _).le hp
  obtain ⟨hu,hv₂⟩ := square_bounds hg h₀ hvD
  have hb (r : Sm → ℝ) := H.weighted_full H' hk ha hk₃ hZ K hh hB hK hT htK (r := r)
  constructor
  · exact hb _ (M.err_measurable hj 1) (err_memLp hg h₀ 1)
      ((Real.sqrt_le_sqrt (hu.trans h₁)).trans_eq (by rw [Real.sqrt_mul hap,Real.sqrt_sq hθ]))
  · intro s hs
    have hm : Measurable (evenErr M.P X) := ((M.err_measurable hj 1).add
      (M.err_measurable hj (-1))).div_const _
    have hi : MemLp (evenErr M.P X) 2 M.P := by
      have hhi := ((err_memLp hg h₀ 1).add (err_memLp hg h₀ (-1))).const_mul (2:ℝ)⁻¹
      unfold evenErr
      simpa only [div_eq_inv_mul,Pi.add_apply] using hhi
    have hq := H.same_parity hZ.2 K hh hB hK hj hs
    unfold J
    simp_rw [hq]
    refine hb _ hm hi ((Real.sqrt_le_sqrt hv₂).trans ?_)
    rw [Real.sqrt_sq (mul_nonneg (Real.exp_pos _).le (variance_nonneg _ _))]
    exact h₁

end LocalEstimates
end
end ConformalPhi4.BMS
