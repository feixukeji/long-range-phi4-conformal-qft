import ConformalPhi4.WardRow
import ConformalPhi4.WardOddFine

/-! The third and fourth rows of Lemma 3.3, for the full nine-derivative
norms, without smooth-field or diagonality assumptions. -/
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
  {z : E3} (x : X) (hz' : z ∈ cube x.val.pos) (full : Bool)
  (hm : Centered full L x.val) (hc₀ : 0 < c) (he₀ : 0 ≤ e)
  (w : ∀ X, Activity σ hσ X)
  (hf : globalFieldNorm L 0 0 (activityRadius c gbar) κ (fun X => w X) ≠ ⊤)
  (ht : globalZeroNorm L 0 0 (referenceRadius L e) (fun X => w X) ≠ ⊤)
  (hw : ∀ X φ, w X (-φ) = -w X φ)

def oddPolynomial (L : ℕ) (e : ℝ) (D : Cov) (μ : Measure Sm) (g m : ℂ)
    (y : Blk) (z : E3) (hz : z ∈ cube y.pos) (full : Bool)
    (w : ∀ X, Activity σ hσ X) : RemainderData σ hσ :=
  fun X φ =>
    if hy : y ∈ X then
      let f := meanMark μ (w X)
      let V := tilde (X := X) (hσ := hσ) L e D g m
      let v := if full then affine ⟨y,hy⟩ hz φ else point ⟨y,hy⟩ hz φ
      Complex.exp (V 0) * fderiv ℝ f 0 v
    else 0

lemma odd_formula {y : Blk} (hy : y ∈ X) (hz : z ∈ cube y.pos)
    (B : TraceBound σ hσ X) (μ : Measure Sm) (D : Cov) (g m : ℂ) :
    oddPolynomial L e D μ g m y z hz full w X =
    (oddPoly (approx ⟨y,hy⟩ hz B full) (meanMark μ (w X)) (tilde L e D g m)) := by
  funext φ
  rw [oddPolynomial,dif_pos hy]
  change _ = Complex.exp _ * fderiv ℝ _ 0 (approx _ _ B full φ)
  rw [approx_apply]

lemma dimension (he : e ≤ 1/5) (he₀ : 0 ≤ e) :
    7/10 ≤ scalingDimension e ∧ scalingDimension e ≤ 3/4 := by
  unfold scalingDimension; constructor <;> linarith

include H hk hh hg ho he ha hc hv hc₀ he₀ hf ht hw in
theorem odd_fits {y : Blk} (hz : z ∈ cube y.pos) (hmid : Centered full L y)
    (hL : 180 ≤ L) :
    RowBounds ho e D.cov M.P g m w (oddPolynomial L e D.cov M.P g m y z hz full w) y
      (activityRadius c gbar) (referenceRadius L e) κ K₀ (oddCharge c G) (gain full L (scalingDimension e)) := by
  intro Z _ X hx hy h8 _ hu
  let x : X := ⟨y,hy⟩
  let B := H.traceBound hk hx.2 ha
  let f := meanMark M.P (w X)
  let V := tilde (X := X) (hσ := hσ) L e D.cov g m
  let J := oddRest (approx x hz B full) f V
  have heq : remFine L e D.cov M.P g m w (oddPolynomial L e D.cov M.P g m y z hz full w) X = J := by
    funext φ
    rw [remFine,odd_formula full w hy hz B]
    rfl
  rw [heq]
  obtain ⟨h₁,h₂,hJ,_,_,hF,hZ⟩ := odd_fine H hk hh hg ho hx h8 ha hc hv x hz full hc₀ w hf ht B
  have hd := dimension he he₀
  have hl (r : ℝ) := odd_origin x hz B full ho hL hx h8 hu hd.1 hd.2 hmid
    (h₁.fixed.smooth 0) (h₂.fixed.smooth 0) (mean_odd w hw M X)
    (fun _ => potential_neg MeasurableSet.univ _ _ _ _) r
  have h₀ := (hF 0).trans_eq (by rw [zero_reg,ENNReal.ofReal_one,mul_one])
  exact ⟨hJ,hF,(hl _).trans (mul_le_mul_of_nonneg_left h₀ zero_le),
    (hl _).trans (mul_le_mul_of_nonneg_left hZ zero_le)⟩

def oddFactor (L : ℕ) (e c G : ℝ) (full : Bool) :=
  loss G * ENNReal.ofReal (gain full L (scalingDimension e)) * oddCharge c G

include H hk hh hg ho he ha hc hv hc₀ he₀ hf ht hw in
theorem odd_rows {y : Blk} (hz : z ∈ cube y.pos) (hmid : Centered full L y)
    (hL : (4096:ℝ)^9 ≤ L) {u : StepInput σ hσ} {K : ∀ X, Activity σ hσ X}
    (T : StepLine M ho u K w y) (h₁ : u.g = g) (h₂ : u.m = m)
    (hs : SupportedOnPolymers L 0 (fun X => w X)) (hy : ∀ X, y ∉ X → ∀ φ, w X φ = 0) :
    let h := activityRadius c gbar
    let t := referenceRadius L e
    let a := oddFactor L e c G full
    let f := globalFieldNorm L 0 0 h κ (fun X => w X)
    let P := oddPolynomial L e D.cov M.P g m y z hz full w
    let v := T.bare - row ho e D.cov g m y P
    globalFieldNorm L 1 0 h κ v ≤ a * f ∧
    globalZeroNorm L 1 0 t v ≤ a * ENNReal.ofReal K₀ *
      (globalZeroNorm L 0 0 t (fun X => w X) + ENNReal.ofReal ((t/h)^9) * f) := by
  have hd := dimension he he₀
  have hd₀ : 0 ≤ scalingDimension e := le_trans (by norm_num) hd.1
  have hl : 180 ≤ L := by exact_mod_cast (by linarith : (180:ℝ) ≤ L)
  have h₀ := odd_fits H hk hh hg ho he ha hc hv full hc₀ he₀ w hf ht hw hz hmid hl
  have h1 : (1:ℝ) ≤ L := by exact_mod_cast ho.pos
  have hp := zero_lt_one.trans_le h1
  have hg' := cube_gain full ho hd.1
  have hr := (pow_le_pow_of_le_one (Real.rpow_nonneg hp.le _)
    (Real.rpow_le_one_of_one_le_of_nonpos h1 (neg_nonpos.mpr hd₀)) (by decide : 3 ≤ 9)).trans hg'
  have hr' : (L:ℝ)^(-(4:ℝ)) ≤ gain full L (scalingDimension e) := by
    refine le_trans ?_ hg'
    rw [← Real.rpow_mul_natCast hp.le]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by push_cast; linarith [hd.2])
  exact sum_row H hk hh hg hd₀ ho ((by decide : 32 ≤ 180).trans hl) he ha hc w hf ht _
    hL (by unfold oddCharge; exact le_self_add) (oddCharge_fin _ _) hr hr' h₀ T h₁ h₂ hs hy

end
end ConformalPhi4.BMS.Projection
