import ConformalPhi4.WardWickDom

/-! Polynomial times the difference of the shifted and unshifted weights.
For the reference jet, the small factor comes entirely from B4. -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Wick
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 900000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {K₁ e : ℝ} {D : CovarianceData K₁ σ L e}
  {X : Finset Blk} {h t κ : ℝ}
open Projection Spatial
variable {z : E3} (x : X) (hz : z ∈ cube x.val.pos) (j : Power)
  (B : TraceBound σ hσ X) {Z : Finset Blk} (ho : Odd L)
  (hu : ∀ x ∈ X, up (L := L) x ∈ Z)
local notation "VX" => Field σ hσ X
variable {U V : Field σ hσ X → ℂ} {n : ℕ} {a b d : ℝ≥0∞}
  {α β k : ℝ}
local notation "R" => restrictSmooth σ hσ X

def diff (U V : VX → ℂ) (ζ φ : VX) := U (ζ+φ) - V φ

def correction (f U V : VX → ℂ) (ζ φ : VX) := f (ζ+φ) * diff U V ζ φ

variable {f : Field σ hσ X → ℂ}

lemma shift_reg (hf : Regular f) (ζ : VX) : Regular (fun φ => f (ζ+φ)) := by
  obtain ⟨K,rfl⟩ := hf
  exact ⟨K.shift ζ,rfl⟩

lemma shift_jet (hf : Regular f) (ζ φ : VX) :
    fieldJet t (fun ψ => f (ζ+ψ)) φ = fieldJet t f (ζ+φ) := by
  obtain ⟨K,rfl⟩ := hf
  exact fieldJet_shift t K ζ φ

theorem correction_jet (ht : 0 < t) (hf : Regular f) (hU : Regular U) (hV : Regular V)
    (hb : Budget t n f b) (ζ φ : VX) (hs : size t ζ ^ n ≤ a) :
    fieldJet t (correction f U V ζ) φ ≤
      a * size t φ ^ n * b * fieldJet t (diff U V ζ) φ := by
  have hg : Regular (diff U V ζ) := (shift_reg hU ζ).sub hV
  refine (fieldJet_mul_le (shift_reg hf ζ) hg ht.le φ).trans ?_
  rw [shift_jet hf]
  refine mul_le_mul_of_nonneg_right ((hb _).trans (mul_le_mul_of_nonneg_right ?_ zero_le)) zero_le
  refine (pow_le_pow_left₀ zero_le (size_add ht ζ φ) n).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right hs zero_le

include B in
theorem correction_dom {μ : Measure Sm} (ht : 0 < t) (hf : Regular f)
    (hU : Regular U) (hV : Regular V) (hb : Budget t n f b)
    (ha : a ≠ ⊤) (hb' : b ≠ ⊤) (hd : d ≠ ⊤)
    (hu : ∀ φ, fieldJet t U φ ≤ d) (hv : ∀ φ, fieldJet t V φ ≤ d)
    (hi : Integrable (fun ζ => fluctReg κ α (R ζ)) μ)
    (hs : ∀ ζ : VX, size t ζ ^ n ≤ a * ENNReal.ofReal (fluctReg κ α ζ)) :
    ∃ K : Sm → Activity σ hσ X,
      (∀ ζ, (K ζ).toFun = correction f U V (R ζ)) ∧ SharpDom μ K := by
  have hc : ContDiff ℝ 9 (Function.uncurry (correction f U V)) :=
    ((smooth_regular hf).comp (contDiff_fst.add contDiff_snd)).mul
      (((smooth_regular hU).comp (contDiff_fst.add contDiff_snd)).sub
        ((smooth_regular hV).comp contDiff_snd))
  refine local_dom B ht n _ hc (fun ζ => (shift_reg hf ζ).mul ((shift_reg hU ζ).sub hV))
    (b := a*b*(d+d)) (by finiteness) _ (fun _ => by unfold fluctReg largeReg; positivity) hi ?_
  intro ζ φ
  have h₁ : fieldJet t (diff U V (R ζ)) φ ≤ d+d := by
    refine (Joint.jet_sub (shift_reg hU (R ζ)) hV t φ).trans ?_
    rw [shift_jet hU]
    exact add_le_add (hu _) (hv _)
  refine (correction_jet ht hf hU hV hb _ φ (hs (R ζ))).trans
    ((mul_le_mul_of_nonneg_left h₁ zero_le).trans_eq ?_)
  ac_rfl

theorem double_reg (hk : 0 ≤ κ) (ζ : VX) :
    fluctReg κ (fluctuationStrength L e α) ζ * fluctReg κ (fluctuationStrength L e α) ζ ≤
      fluctReg (4*κ) (fluctuationStrength L e (2*α)) ζ := by
  have he : 0 ≤ gradientEnergy ζ := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> simp
  unfold fluctReg largeReg fluctuationStrength
  simp only [← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_nonneg hk he]

include B in
theorem correction_star {μ : Measure Sm} (ht : 0 < t) (hf : Regular f)
    (hU : Regular U) (hV : Regular V) (hb : Budget t n f b)
    (hk : 0 ≤ κ) (ha : a ≠ ⊤) (hb' : b ≠ ⊤) (hd : d ≠ ⊤)
    (hu : ∀ φ, fieldJet t U φ ≤ d) (hv : ∀ φ, fieldJet t V φ ≤ d)
    (hi : Integrable (fun ζ => fluctReg κ (fluctuationStrength L e α) (R ζ)) μ)
    (hi' : Integrable (fun ζ => fluctReg (4*κ) (fluctuationStrength L e (2*α)) (R ζ)) μ)
    (hr : (∫ ζ, fluctReg (4*κ) (fluctuationStrength L e (2*α)) (R ζ) ∂μ) ≤ 2^X.card)
    (hs : ∀ ζ : VX, size t ζ ^ n ≤ a * ENNReal.ofReal (fluctReg κ (fluctuationStrength L e α) ζ))
    {q : ℝ≥0∞} (hq : q ≠ ⊤)
    (hp : fluctNorm t κ (fluctuationStrength L e α) (diff U V) ≤ q) :
    zeroFieldNorm t (fun φ => ∫ ζ, correction f U V (R ζ) φ ∂μ) ≤ a*b*q*2^X.card := by
  obtain ⟨K,hK,hD⟩ := correction_dom B ht hf hU hV hb ha hb' hd hu hv hi hs
  have hm (ζ : VX) :
      zeroFieldNorm t (diff U V ζ) ≤ q * ENNReal.ofReal (fluctReg κ (fluctuationStrength L e α) ζ) :=
    (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (by unfold fluctReg largeReg; positivity)).ne'
      ENNReal.ofReal_ne_top).mp ((le_iSup (f := fun z => zeroFieldNorm t (diff U V z) /
        ENNReal.ofReal (fluctReg κ (fluctuationStrength L e α) z)) ζ).trans hp)
  have hfin : a*b*q ≠ ⊤ := by finiteness
  have h₁ := hD.average_jet_le B t 0 (hi'.const_mul (a*b*q).toReal)
    (fun _ => mul_nonneg ENNReal.toReal_nonneg (by unfold fluctReg largeReg; positivity))
  simp only [hK] at h₁
  refine (h₁ ?_).trans ?_
  · intro ζ
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hfin]
    have h₂ := correction_jet ht hf hU hV hb _ 0 (hs (R ζ))
    rw [show size t (0 : VX) = 1 by simp [size],one_pow,mul_one] at h₂
    refine h₂.trans ((mul_le_mul_of_nonneg_left (hm _) zero_le).trans ?_)
    have h₃ := ENNReal.ofReal_le_ofReal (double_reg (L := L) (e := e) (α := α) hk (R ζ))
    rw [ENNReal.ofReal_mul (by unfold fluctReg largeReg; positivity)] at h₃
    exact le_trans (le_of_eq (by ac_rfl)) (mul_le_mul_of_nonneg_left h₃ zero_le)
  · rw [integral_const_mul,ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hfin]
    refine mul_le_mul_of_nonneg_left ((ENNReal.ofReal_le_ofReal hr).trans_eq ?_) zero_le
    rw [ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]

end
end ConformalPhi4.BMS.Wick
