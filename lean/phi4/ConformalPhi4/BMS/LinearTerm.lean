import ConformalPhi4.BMS.LinearSum
import ConformalPhi4.BMS.LinearTaylor

/-! 小集、非小集两种情形的带权逐项界。 -/
open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Order.Linear
open Flow Flow.FC Tiling Classical
open private Order.Fluct.uncovered_smooth from ConformalPhi4.BMS.FluctuationTerm
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

variable {n σ L : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk}
  {K₁ K Kᵥ Cₗ A κ κ' c cmin G ε d p η δ h t r : ℝ}
  {D : CovarianceData K₁ σ L ε} {M : FluctuationLaw D} {u : StepInput σ hσ}
local notation "H₀" => activityRadius c d
local notation "T₀" => referenceRadius L ε
local notation "Δ" => scalingDimension ε

def expense (n : ℕ) (K₁ K cmin G : ℝ) :=
  (1 + ENNReal.ofReal (factor n (control cmin G))) * subFee n K₁ cmin G * fineFee n K
def baseCost (n : ℕ) (K₁ K cmin G : ℝ) :=
  (1:ℝ≥0∞) + ENNReal.ofReal ((4096:ℝ)^8) * expense n K₁ K cmin G

lemma baseCost_fin : baseCost n K₁ K cmin G ≠ ⊤ := by
  unfold baseCost expense subFee fineFee polyFee; finiteness

lemma baseCost_ge : 1 ≤ baseCost n K₁ K cmin G := le_self_add

private lemma cost_large : fineFee n K ≤ baseCost n K₁ K cmin G := by
  unfold baseCost
  refine le_trans ?_ le_add_self
  refine le_trans ?_ (le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4096))))
  exact le_mul_of_one_le_left zero_le (one_le_mul_of_one_le_of_one_le le_self_add subFee_ge)

private lemma small_weight {F U B a b : ℝ≥0∞}
    (hw : a * ((2:ℝ≥0∞)^X.card * 2^Z.card) ≤ ENNReal.ofReal ((4096:ℝ)^8) * b)
    (hh : B ≤ 1 + ENNReal.ofReal (factor n (control cmin G)))
    (hf : F ≤ B * 2^Z.card * (ENNReal.ofReal (delta L Δ) *
      (subFee n K₁ cmin G * (fineFee n K * 2^X.card * U)))) :
    a * F ≤ (baseCost n K₁ K cmin G * ENNReal.ofReal (delta L Δ)) * (b * U) := by
  have h := mul_le_mul_of_nonneg_left (hf.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh zero_le) zero_le)) (show 0 ≤ a from zero_le)
  refine h.trans ?_
  have he (a c d e f g h u : ℝ≥0∞) : a * (c * d * (e * (f * (g * h * u)))) =
      (a * (h * d)) * (c * f * g * e * u) := by ac_rfl
  rw [he]
  refine (mul_le_mul_of_nonneg_right hw zero_le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_self : ENNReal.ofReal ((4096:ℝ)^8) *
      expense n K₁ K cmin G ≤ baseCost n K₁ K cmin G) zero_le) zero_le)
  unfold expense
  exact le_of_eq (by ac_rfl)

private lemma large_weight (ho : Odd L) (hl : (4096:ℝ)^9 ≤ L)
    (hx : IsPoly L 0 X) (he : X.image (up (L := L)) = Z) (h9 : 9 ≤ X.card)
    (he₀ : 0 < ε) {F U : ℝ≥0∞}
    (hf : F ≤ (fineFee n K * 2^X.card * U) * 2^Z.card) :
    polymerWeight L 0 Z * F ≤ (baseCost n K₁ K cmin G * ENNReal.ofReal (delta L Δ)) *
      (polymerWeight L 0 X * U) := by
  have hL : 1 ≤ (L:ℝ) := by exact_mod_cast ho.pos
  have hp := zero_lt_one.trans_le hL
  have hδ : 1 ≤ ENNReal.ofReal ((L:ℝ)^4) * ENNReal.ofReal (delta L Δ) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.one_le_ofReal.mpr
    unfold delta Projection.evenRate
    rw [show (L:ℝ)^4 * (2 * (12150 * (L:ℝ)^(-(2*Δ+2)))) =
        24300 * ((L:ℝ)^4 * (L:ℝ)^(-(2*Δ+2))) by ring,
      ← Real.rpow_natCast (L:ℝ) 4,← Real.rpow_add hp]
    exact one_le_mul_of_one_le_of_one_le (by norm_num)
      (Real.one_le_rpow hL (by unfold scalingDimension; push_cast; linarith))
  have hw := cover_large ho hl (by norm_num : (0:ℝ) ≤ 10) hx he h9
  have hg := le_mul_of_one_le_right (show 0 ≤ polymerWeight L 0 Z *
    ((2:ℝ≥0∞)^X.card * 2^Z.card) from zero_le) hδ
  rw [← mul_assoc _ (ENNReal.ofReal ((L:ℝ)^4))] at hg
  have hn := hg.trans (mul_le_mul_of_nonneg_right hw zero_le)
  refine (mul_le_mul_of_nonneg_left hf zero_le).trans ?_
  have hm := mul_le_mul hn (mul_le_mul_of_nonneg_right
    (cost_large (n := n) (K₁ := K₁) (K := K) (cmin := cmin) (G := G)) (show 0 ≤ U from zero_le))
      zero_le zero_le
  have aux (a b c e f : ℝ≥0∞) : a * (b*c*e*f) = a*(c*f)*(b*e) := by ac_rfl
  rw [aux]
  exact hm.trans_eq (by ac_rfl)

namespace Setup
variable (B : Setup n K₁ K Kᵥ Cₗ A κ κ' c cmin G σ L hσ ε d p η δ D M u)
include B

lemma bg (ho : Odd L) (hz : IsPoly L 1 Z) (X : Finset Blk) :
    let W := uncovered (hσ := hσ) (Z := Z) L ε D.cov u.g u.m X
    let Y := blockRegion Z \ scaledRegion L X
    ContDiff ℝ n W ∧
    (∀ φ, fieldJet n H₀ W φ ≤ ENNReal.ofReal (2^Z.card * Real.exp (-(d/4) * quarticOn Y φ))) ∧
    (∀ φ, fieldJet n H₀ W φ ≤ 2^Z.card) ∧ ∀ φ, fieldJet n T₀ W φ ≤ 2^Z.card := by
  intro W Y
  have hy : MeasurableSet Y := (region_meas _).diff (scaled_meas ho.pos X)
  have hv := (B.localEst.stability Z 1 hz.2 Y hy Set.sdiff_subset _ _ B.hcoup).2.2
  have hm : (2:ℝ≥0∞)^positiveBlocks Z Y ≤ 2^Z.card :=
    pow_le_pow_right₀ (by norm_num) (card_filter_le _ _)
  have hb (φ) : fieldJet n H₀ W φ ≤ ENNReal.ofReal (2^Z.card * Real.exp (-(d/4) * quarticOn Y φ)) := by
    exact (hv φ).1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ one_le_two (card_filter_le _ _)) (Real.exp_pos _).le))
  refine ⟨Order.Fluct.uncovered_smooth ho B.hs n X,hb,fun φ => ?_,fun φ => (hv φ).2.trans hm⟩
  have hq : 0 ≤ quarticOn Y φ := sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
  have he : Real.exp (-(d/4)*quarticOn Y φ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith [B.hd.1]) hq)
  refine (hb φ).trans ((ENNReal.ofReal_le_ofReal
    (mul_le_of_le_one_right (by positivity) he)).trans_eq ?_)
  rw [ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]

theorem weighted_term (ho : Odd L) (hl : (4096:ℝ)^9 ≤ L)
    (hz : IsPoly L 1 Z) (hi : X ∈ fibre L Z) :
    let F := term ho ε D.cov M.P u Z X
    let a := baseCost n K₁ K cmin G * ENNReal.ofReal (delta L Δ)
    ContDiff ℝ n F ∧
    polymerWeight L 0 Z * fieldNorm n H₀ κ F ≤
      a * (polymerWeight L 0 X * fieldNorm n H₀ κ (u.R X)) ∧
    polymerWeight L 0 Z * zeroFieldNorm n T₀ F ≤
      a * (polymerWeight L 0 X * star n H₀ T₀ κ (u.R X)) := by
  intro F a
  obtain ⟨hx,he⟩ := info hi
  have hu := into hi
  have hd : 7/10 ≤ Δ := by unfold scalingDimension; linarith [B.he.2]
  have hd' : 0 ≤ Δ := by linarith
  let T : Field σ hσ Z →L[ℝ] Field σ hσ X := ⟨_,continuous_shrinkField ho hu Δ⟩
  have ht (v) (hv : directionNorm σ hσ Z v ≤ 1) : directionNorm σ hσ X (T v) ≤ 1 :=
    (direction_shrinkField ho hu _ v).trans (mul_le_one₀
      (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast ho.pos) (neg_nonpos.mpr hd'))
      (apply_nonneg _ _) hv)
  obtain ⟨hv,hv₀,hv₁,hv₂⟩ := B.bg ho hz X
  have hh := zero_le_one.trans B.hh
  have hT := zero_le_one.trans B.ht
  unfold F term localTerm
  simp only [dif_pos hu]
  by_cases h8 : X.card ≤ 8
  · simp only [if_pos h8]
    have hZ : Z.card ≤ 8 := he ▸ card_image_le.trans h8
    obtain ⟨⟨hf,hU,_,hj,hz'⟩,heven,hflat⟩ := B.fine hx h8
    have hf' := hf.comp T.contDiff
    have hw := cover_weight ho hl (by norm_num : (0:ℝ) ≤ 10) hx he
    refine ⟨hf'.mul hv,small_weight hw le_add_self ?_,small_weight hw le_self_add ?_⟩
    · refine iSup_le fun φ => (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr
        (show 0 < largeReg κ φ from Real.exp_pos _)).ne' ENNReal.ofReal_ne_top).mpr ?_
      have ha := B.taylor_bound ho hz hZ hx h8 hu hf heven hflat hU hj φ
      refine (Fluct.jet_mul hh hf' hv φ).trans ((mul_le_mul ha (hv₀ φ) zero_le zero_le).trans ?_)
      have hq : 0 ≤ quarticOn (blockRegion Z \ scaledRegion L X) φ :=
        sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
      have hC : 0 < control cmin G := by have := B.hc; have := B.hG; unfold control; positivity
      rw [mul_right_comm,mul_right_comm (ENNReal.ofReal (factor ..) * _)]
      exact mul_le_mul_of_nonneg_right (Projection.absorption
        (factor_pos n hC).le B.hd.1 hq _ φ) zero_le
    · rw [one_mul,mul_comm ((2:ℝ≥0∞)^Z.card)]
      exact (Fluct.jet_mul hT hf' hv 0).trans (mul_le_mul
        ((origin B.hn ho B.hl hx h8 hu hd hf heven hflat T₀).trans
          (mul_le_mul_of_nonneg_left hz' zero_le)) (hv₂ _) zero_le zero_le)
  · simp only [if_neg h8]
    obtain ⟨hf,_,_,hj,hz'⟩ := B.avg hx
    have hf' := hf.comp T.contDiff
    have h9 : 9 ≤ X.card := by omega
    refine ⟨hf'.mul hv,large_weight ho hl hx he h9 B.he.1 ?_,
      large_weight ho hl hx he h9 B.he.1 ?_⟩
    · refine iSup_le fun φ => (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr
        (show 0 < largeReg κ φ from Real.exp_pos _)).ne' ENNReal.ofReal_ne_top).mpr ?_
      have hs := (Projection.scaled_reg B.hk.le ho (by have := B.hl; omega) B.he.2 hz hx hu φ).trans
        (regulatorOn_le_large B.hk.le _ _)
      rw [mul_right_comm _ ((2:ℝ≥0∞)^Z.card)]
      exact (Fluct.jet_mul hh hf' hv _).trans (mul_le_mul
        ((Fluct.jet_pull T ht hf _ _).trans ((hj _).trans (mul_le_mul_of_nonneg_left
          (ENNReal.ofReal_le_ofReal hs) zero_le))) (hv₁ _) zero_le zero_le)
    · refine (Fluct.jet_mul hT hf' hv 0).trans (mul_le_mul
        ((Fluct.jet_pull T ht hf _ _).trans ?_) (hv₂ _) zero_le zero_le)
      rw [map_zero]; exact hz'

end Setup
end
end ConformalPhi4.BMS.Order.Linear
