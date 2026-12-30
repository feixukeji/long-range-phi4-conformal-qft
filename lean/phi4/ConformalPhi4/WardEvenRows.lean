import ConformalPhi4.WardEvenFine
import ConformalPhi4.WardOddRows

/-! Second row of Lemma 3.3 in the two polymer norms. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Projection
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 700000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk} {h t κ d s : ℝ}
open Spatial
variable {K₁ K₀ Kv CL A κ' c G e gbar p : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D}
  (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c (1/8) G σ L hσ e gbar p D M)
  (hk : 0 ≤ κ) (hh : 0 < activityRadius c gbar)
  (hg : 0 < gbar) (hd : 0 ≤ scalingDimension e)
  (ho : Odd L) (hl : 32 ≤ L) (he : e ≤ 1/5)
  (hz : IsPoly L 1 Z) (hsmall : Z.card ≤ 8)
  (hx : IsPoly L 0 X) (h8 : X.card ≤ 8) (hu : ∀ x ∈ X, up (L := L) x ∈ Z)
variable {g m : ℂ} (ha : 0 ≤ fluctuationStrength L e κ')
  (hc : InCouplingRange A gbar (1/6) g m)
  (hv : ‖densityZero g m (ctAt L e D.cov)‖ ≤ Real.log 2)
  {z : E3} (x : X) (hz' : z ∈ cube x.val.pos)
  (hm : Centered true L x.val) (hc₀ : 0 < c) (he₀ : 0 ≤ e)
  (w : ∀ X, Activity σ hσ X)
  (hf : globalFieldNorm L 0 0 (activityRadius c gbar) κ (fun X => w X) ≠ ⊤)
  (ht : globalZeroNorm L 0 0 (referenceRadius L e) (fun X => w X) ≠ ⊤)
  (hw : ∀ X φ, w X (-φ) = w X φ)

def evenPolynomial (L : ℕ) (e : ℝ) (D : Cov) (μ : Measure Sm) (g m : ℂ)
    (y : Blk) (z : E3) (hz : z ∈ cube y.pos)
    (w : ∀ X, Activity σ hσ X) : RemainderData σ hσ :=
  fun X φ =>
    if hy : y ∈ X then
      evenPoly ⟨y,hy⟩ hz (meanMark μ (w X)) (tilde L e D g m) φ
    else 0

include H hk hh hg ho he ha hc hv hc₀ he₀ hf ht hw in
theorem even_fits {y : Blk} (hz : z ∈ cube y.pos) (hmid : Centered true L y)
    (hL : 180 ≤ L) :
    RowBounds ho e D.cov M.P g m w (evenPolynomial L e D.cov M.P g m y z hz w) y
      (activityRadius c gbar) (referenceRadius L e) κ K₀ (evenCharge c G) (evenRate L (scalingDimension e)) := by
  intro Z _ X hx hy h8 _ hu
  let x : X := ⟨y,hy⟩
  let B := H.traceBound hk hx.2 ha
  let f := meanMark M.P (w X)
  let V := tilde (X := X) (hσ := hσ) L e D.cov g m
  let J := evenRest x hz f V
  have heq : remFine L e D.cov M.P g m w (evenPolynomial L e D.cov M.P g m y z hz w) X = J := by
    funext φ
    rw [remFine,evenPolynomial,dif_pos hy]
    exact (evenRest_eq x hz φ).symm
  rw [heq]
  obtain ⟨hJ,hz₀,hF,hZ⟩ := even_fine H hk hh hg ho hx h8 ha hc hv x hz hc₀ w hf ht B
  have hd := dimension he he₀
  have hl (r : ℝ) := even_origin x hz ho hL hx h8 hu hd.1 (hmid rfl)
    (smooth_regular hJ) (evenRest_even x hz (mean_even w hw M X)
      (fun _ => potential_neg MeasurableSet.univ _ _ _ _)) hz₀ r
  have h₀ := (hF 0).trans_eq (by rw [zero_reg,ENNReal.ofReal_one,mul_one])
  exact ⟨hJ,hF,(hl _).trans (mul_le_mul_of_nonneg_left h₀ zero_le),
    (hl _).trans (mul_le_mul_of_nonneg_left hZ zero_le)⟩

def evenFactor (L : ℕ) (e c G : ℝ) :=
  loss G * ENNReal.ofReal (evenRate L (scalingDimension e)) * evenCharge c G

include H hk hh hg ho he ha hc hv hc₀ he₀ hf ht hw in
theorem even_rows {y : Blk} (hz : z ∈ cube y.pos) (hmid : Centered true L y)
    (hL : (4096:ℝ)^9 ≤ L) {u : StepInput σ hσ} {K : ∀ X, Activity σ hσ X}
    (T : StepLine M ho u K w y) (h₁ : u.g = g) (h₂ : u.m = m)
    (hs : SupportedOnPolymers L 0 (fun X => w X)) (hy : ∀ X, y ∉ X → ∀ φ, w X φ = 0) :
    let h := activityRadius c gbar
    let t := referenceRadius L e
    let a := evenFactor L e c G
    let f := globalFieldNorm L 0 0 h κ (fun X => w X)
    let P := evenPolynomial L e D.cov M.P g m y z hz w
    let v := T.bare - row ho e D.cov g m y P
    globalFieldNorm L 1 0 h κ v ≤ a * f ∧
    globalZeroNorm L 1 0 t v ≤ a * ENNReal.ofReal K₀ *
      (globalZeroNorm L 0 0 t (fun X => w X) + ENNReal.ofReal ((t/h)^9) * f) := by
  have hd := dimension he he₀
  have hd₀ : 0 ≤ scalingDimension e := le_trans (by norm_num) hd.1
  have hl : 180 ≤ L := by exact_mod_cast (by linarith : (180:ℝ) ≤ L)
  have h₀ := even_fits H hk hh hg ho he ha hc hv hc₀ he₀ w hf ht hw hz hmid hl
  have h1 : (1:ℝ) ≤ L := by exact_mod_cast ho.pos
  have hp := zero_lt_one.trans_le h1
  have hr' : (L:ℝ)^(-(4:ℝ)) ≤ evenRate L (scalingDimension e) := by
    refine (Real.rpow_le_rpow_of_exponent_le h1
      (show -(4:ℝ) ≤ -(2*scalingDimension e+2) by linarith [hd.2])).trans ?_
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have hr : ((L:ℝ)^(-scalingDimension e))^9 ≤ evenRate L (scalingDimension e) := by
    refine le_trans ?_ hr'
    rw [← Real.rpow_mul_natCast hp.le]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by push_cast; linarith [hd.1])
  exact sum_row H hk hh hg hd₀ ho ((by decide : 32 ≤ 180).trans hl) he ha hc w hf ht _
    hL (evenCharge_one _ _) (evenCharge_fin _ _) hr hr' h₀ T h₁ h₂ hs hy

end
end ConformalPhi4.BMS.Projection
