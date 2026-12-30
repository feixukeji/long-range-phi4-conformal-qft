import ConformalPhi4.WardSourceBound
import ConformalPhi4.WardPlans

/-! 零外场处以 B6(i) 的涨落调节子重新估计九阶喷射。 -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal
namespace ConformalPhi4.BMS

open Flow Flow.FC Tiling Source FluctuationLaw JetN
noncomputable section
variable {K₁ K₀ Kv CL A κ κ' c γ G e gbar p K₃ CL₃ G₃ : ℝ} {σ L : ℕ} {hσ : 2 ≤ σ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D} {Z : Finset Blk} {j : E3 → ℝ}

lemma fluctReg_half_sq (ζ : Field σ hσ Z) :
    (fluctReg (κ/2) (fluctuationStrength L e (κ'/2)) ζ)^2 =
      fluctReg κ (fluctuationStrength L e κ') ζ := by
  unfold fluctReg largeReg fluctuationStrength
  simp only [← Real.exp_add,pow_two]
  congr 1; ring

namespace LocalEstimates

variable (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
  (H' : LocalEstimates K₁ K₃ Kv CL₃ A (κ/2) (κ'/2) c γ G₃ σ L hσ e gbar p D M)
  (hk : 0 ≤ κ) (hk₃ : 0 ≤ K₃) {i : ℕ} (hZ : IsPoly L i Z)
  (K : Activity σ hσ Z) {t B : ℝ} (hh : referenceRadius L e ≤ activityRadius c gbar)
  (hB : 0 ≤ B) (hK : fieldNorm (activityRadius c gbar) (κ/2) K ≤ ENNReal.ofReal B)
  (ht : 0 ≤ t)
  (htK : zeroFieldNorm (referenceRadius L e) K +
    ENNReal.ofReal ((referenceRadius L e / activityRadius c gbar)^9) *
      fieldNorm (activityRadius c gbar) (κ/2) K ≤ ENNReal.ofReal t)

include H H' hk hk₃ hZ hh hB hK ht htK

theorem weighted_star_jet {r : Sm → ℝ} (hm : Measurable r) (hr : MemLp r 2 M.P)
    (f : Field σ hσ Z) (hf : directionNorm σ hσ Z f ≤ referenceRadius L e)
    (hL : 0 < L) :
    Jn 9 (fun s : ℝ => ∫ ζ, (r ζ : ℂ) * K (restrictSmooth σ hσ Z ζ + s • f) ∂M.P) 0 ≤
      K₃ * t * (Real.sqrt (∫ ζ, (r ζ)^2 ∂M.P) * Real.sqrt (2^Z.card)) := by
  have hp : 0 < referenceRadius L e := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hL) _
  let R := fun ζ => fluctReg (κ/2) (fluctuationStrength L e (κ'/2)) (restrictSmooth σ hσ Z ζ)
  obtain ⟨_,hi,_,_,hlim,_⟩ := H.regulator Z i hZ.2 0
  have hi' : Integrable (fun ζ => (R ζ)^2) M.P := by simp only [R,fluctReg_half_sq]; exact hi
  have hlim' : (∫ ζ, (R ζ)^2 ∂M.P) ≤ 2^Z.card := by simp only [R,fluctReg_half_sq]; exact hlim
  have hR (ζ) : 0 ≤ R ζ := by unfold R fluctReg largeReg; positivity
  obtain ⟨hi₀,hh₀⟩ := Source.weighted hr le_rfl hR hi' hlim'
  have hd := H.weighted_jet_majorant hk hZ.2 K (hp.trans_le hh) hB hK hm hr 0 f (hf.trans hh)
    (hi₀.const_mul (K₃*t))
  simp only [zero_add] at hd
  refine (hd ?_).trans ?_
  · intro ζ
    have hb := (H'.taylorFluctuation i Z hZ K
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top htK)).2.2.1 (restrictSmooth σ hσ Z ζ)
    have hA := (diagonalJet_le_activityJet _ hp K.smooth (restrictSmooth σ hσ Z ζ) f hf
      (n := 9) le_rfl).trans (hb.trans (mul_le_mul_of_nonneg_left htK zero_le))
    have hv : 0 ≤ K₃ * R ζ := mul_nonneg hk₃ (hR ζ)
    rw [← ENNReal.ofReal_mul hv] at hA
    have h₁ := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hv ht)).mp hA
    exact (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)).trans_eq (by ring)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hh₀ (mul_nonneg hk₃ ht)

theorem source_star_jet (hj : Ward1.BC j) {T : ℝ} (hT : ∫ x, |j x| ≤ T)
    (f : Field σ hσ Z) (hf : directionNorm σ hσ Z f ≤ referenceRadius L e) (hL : 0 < L) :
    let a := Real.exp (K₁*T^2) * K₁
    let θ := ∫ x, |j x|
    let J := M.changeSource j K 1
    Jn 9 (fun s : ℝ => J (s • f)) 0 ≤ K₃*t*(Real.sqrt a * θ * Real.sqrt (2^Z.card)) ∧
    ∀ s : ℂ, (∀ ψ, s * K (-ψ) = K ψ) →
      Jn 9 (fun u : ℝ => (J (u • f) + s * J (-(u • f))) / 2) 0 ≤
        K₃*t*(a * θ^2 * Real.sqrt (2^Z.card)) := by
  have := M.probability
  intro a θ J
  let X := smearSource j
  have hθ : 0 ≤ θ := integral_nonneg fun _ => abs_nonneg _
  obtain ⟨hg,h₀,hv⟩ := M.smearSource_gaussian hj
  have hk' := ((abs_nonneg _).trans (M.kernel_bound 0 0)).trans D.gammaOrigin
  have hv' : Var[X;M.P] ≤ K₁*θ^2 := hv.trans
    (mul_le_mul_of_nonneg_right D.gammaOrigin (sq_nonneg _))
  have hvT := hv'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθ hT 2) hk')
  have h₁ : Real.exp (K₁*T^2) * Var[X;M.P] ≤ a * θ^2 := by
    unfold a
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hv' (Real.exp_pos _).le
  have ha : 0 ≤ a := mul_nonneg (Real.exp_pos _).le hk'
  obtain ⟨hu,hv₂⟩ := square_bounds hg h₀ hvT
  have hb (r : Sm → ℝ) := H.weighted_star_jet H' hk hk₃ hZ K hh hB hK ht htK (r := r)
  constructor
  · refine (hb _ (M.err_measurable hj 1) (err_memLp hg h₀ 1) f hf hL).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) (by positivity))
    exact (Real.sqrt_le_sqrt (hu.trans h₁)).trans_eq
      (by rw [Real.sqrt_mul ha,Real.sqrt_sq hθ])
  · intro s hs
    have hm : Measurable (evenErr M.P X) := ((M.err_measurable hj 1).add
      (M.err_measurable hj (-1))).div_const _
    have hi : MemLp (evenErr M.P X) 2 M.P := by
      have hhi := ((err_memLp hg h₀ 1).add (err_memLp hg h₀ (-1))).const_mul (2:ℝ)⁻¹
      unfold evenErr
      simpa only [div_eq_inv_mul,Pi.add_apply] using hhi
    have hp : 0 < referenceRadius L e := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hL) _
    have hq := H.same_parity hZ.2 K (hp.trans_le hh) hB hK hj hs
    unfold J
    simp_rw [hq]
    refine (hb _ hm hi f hf hL).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) (by positivity))
    refine (Real.sqrt_le_sqrt hv₂).trans ?_
    rw [Real.sqrt_sq (mul_nonneg (Real.exp_pos _).le (variance_nonneg _ _))]
    exact h₁

end LocalEstimates
end
end ConformalPhi4.BMS
