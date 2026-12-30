import ConformalPhi4.WardSourceCov
import ConformalPhi4.WardShift
import ConformalPhi4.Model

/-! 对有 L² 权的涨落积分求九阶方向喷射。 -/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal
namespace ConformalPhi4.BMS

open Flow Flow.FC Tiling JetN
noncomputable section

variable {σ : ℕ} {hσ : 2 ≤ σ} {Z : Finset Blk}

private theorem norm_mix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    ‖a • x + b • y‖^2 ≤ a * ‖x‖^2 + b * ‖y‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
  have h : (a*‖x‖+b*‖y‖)^2 + a*b*(‖x‖-‖y‖)^2 = (a+b)*(a*‖x‖^2+b*‖y‖^2) := by ring
  rw [hab,one_mul] at h
  exact le_of_le_of_eq (le_add_of_nonneg_right (by positivity)) h

theorem gradient_convex :
    ConvexOn ℝ Set.univ (gradientEnergy (σ := σ) (hσ := hσ) (X := Z)) := by
  refine ⟨convex_univ,fun x _ y _ a b ha hb hab => ?_⟩
  simp only [gradientEnergy, smul_eq_mul,mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun z _ => sum_le_sum fun k _ => ?_
  split
  · simp
  · exact norm_mix ((x.val.ofLp z).ofLp k) ((y.val.ofLp z).ofLp k) ha hb hab

lemma largeReg_line {κ : ℝ} (hk : 0 ≤ κ) (x f : Field σ hσ Z) {s t : ℝ} (ht : |t-s| < 1) :
    largeReg κ (x+t • f) ≤ largeReg κ (x+(s-1) • f) + largeReg κ (x+(s+1) • f) := by
  let _ : MeasurableSpace (Field σ hσ Z) := borel _
  have h := Fld.cvx_line gradient_convex x f ht
  let a := (t-s+1)/2
  have ha : 0 ≤ a := by unfold a; linarith [(abs_lt.mp ht).1]
  have hb : a ≤ 1 := by unfold a; linarith [(abs_lt.mp ht).2]
  let X := gradientEnergy (x+(s-1) • f)
  let Y := gradientEnergy (x+(s+1) • f)
  have hle : gradientEnergy (x+t • f) ≤ max X Y := by
    refine h.trans ?_
    change (1-a)*X+a*Y ≤ _
    nlinarith [le_max_left X Y,le_max_right X Y]
  rcases le_max_iff.mp hle with h₁|h₁
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h₁ hk)).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h₁ hk)).trans
      (le_add_of_nonneg_left (Real.exp_pos _).le)

theorem Activity.line_bound (K : Activity σ hσ Z) {h κ B : ℝ} (hh : 0 < h)
    (hB : 0 ≤ B) (hK : fieldNorm h κ K ≤ ENNReal.ofReal B)
    (x f : Field σ hσ Z) (hf : directionNorm σ hσ Z f ≤ h) (t : ℝ) :
    Jn 9 (fun s : ℝ => K (x+s • f)) t ≤ B * largeReg κ (x+t • f) := by
  have hj := diagonalJet_le_activityJet (directionNorm σ hσ Z) hh K.smooth (x+t • f) f hf (n := 9) le_rfl
  have h₁ := (fieldJet_le_fieldNorm_mul h κ K (x+t • f)).trans (mul_le_mul_of_nonneg_right hK zero_le)
  rw [← ENNReal.ofReal_mul hB] at h₁
  have h₂ : Jn 9 (fun s : ℝ => K (x+t • f+s • f)) 0 ≤ B * largeReg κ (x+t • f) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB (Real.exp_pos _).le)).mp (hj.trans h₁)
  have h₃ := Jn_shift 9 (fun u : ℝ => K (x+u • f)) t 0
  simp only [add_zero,add_smul,add_assoc] at h₃ h₂
  exact h₃.ge.trans h₂

variable {K₁ K₀ Kv CL A κ κ' c γ G e gbar p : ℝ} {L : ℕ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D}

theorem LocalEstimates.weighted_reg
    (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
    {i : ℕ} (hz : ∀ z ∈ Z, z.lev = i) {r : Sm → ℝ} (hr : MemLp r 2 M.P)
    (φ : Field σ hσ Z) :
    let R := fun ζ => largeReg (κ/2) (restrictSmooth σ hσ Z ζ + φ)
    Integrable (fun ζ => |r ζ| * R ζ) M.P ∧ (∫ ζ, |r ζ| * R ζ ∂M.P) ≤
      Real.sqrt (∫ ζ, (r ζ)^2 ∂M.P) * Real.sqrt (2^Z.card * largeReg (2*κ) φ) := by
  intro R
  have he (ζ) : (R ζ)^2 = largeReg κ (restrictSmooth σ hσ Z ζ + φ) := by
    unfold R largeReg
    rw [pow_two,← Real.exp_add]; congr 1; ring
  obtain ⟨hi,_,_,hb,_⟩ := H.regulator Z i hz φ
  refine Source.weighted hr le_rfl (fun _ => (Real.exp_pos _).le) ?_ ?_
  · simp_rw [he]; exact hi
  · simp_rw [he]; exact hb

theorem LocalEstimates.weighted_jet_majorant
    (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
    (hk : 0 ≤ κ) {i : ℕ} (hz : ∀ z ∈ Z, z.lev = i)
    (K : Activity σ hσ Z) {h B : ℝ} (hh : 0 < h) (hB : 0 ≤ B)
    (hK : fieldNorm h (κ/2) K ≤ ENNReal.ofReal B)
    {r : Sm → ℝ} (hm : Measurable r) (hr : MemLp r 2 M.P)
    (φ f : Field σ hσ Z) (hf : directionNorm σ hσ Z f ≤ h)
    {W : Sm → ℝ} (hiW : Integrable W M.P)
    (hW : ∀ ζ, |r ζ| * Jn 9 (fun t : ℝ => K (restrictSmooth σ hσ Z ζ + (φ+t • f))) 0 ≤ W ζ) :
    Jn 9 (fun t : ℝ => ∫ ζ, (r ζ : ℂ) * K (restrictSmooth σ hσ Z ζ + (φ+t • f)) ∂M.P) 0 ≤
      ∫ ζ, W ζ ∂M.P := by
  let R := fun (ψ : Field σ hσ Z) ζ => |r ζ| * largeReg (κ/2) (restrictSmooth σ hσ Z ζ + ψ)
  let U := fun ζ (t : ℝ) => (r ζ : ℂ) * K (restrictSmooth σ hσ Z ζ + (φ+t • f))
  have hi (ψ) : Integrable (R ψ) M.P := (H.weighted_reg hz hr ψ).1
  have hmu (t) : Measurable (fun ζ => U ζ t) :=
    (Complex.continuous_ofReal.measurable.comp hm).mul (K.shift_measurable _)
  have hd (ζ) : ContDiff ℝ 9 (U ζ) :=
    contDiff_const.mul (K.smooth.comp (contDiff_const.add (contDiff_const.add
      (contDiff_id.smul contDiff_const))))
  have hb (ζ t) : Jn 9 (U ζ) t ≤ B * R (φ+t • f) ζ := by
    simp only [U,Jn_smul,Complex.norm_real,Real.norm_eq_abs]
    have h₁ := K.line_bound hh hB hK (restrictSmooth σ hσ Z ζ + φ) f hf t
    simp only [add_assoc] at h₁
    exact (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)).trans_eq (by unfold R; ring)
  have hdom (s : ℝ) : ∃ b : Sm → ℝ, Integrable b M.P ∧
      ∀ ζ, ∀ t ∈ Metric.ball s 1, Jn 9 (U ζ) t ≤ b ζ := by
    refine ⟨fun ζ => B * (R (φ+(s-1) • f) ζ + R (φ+(s+1) • f) ζ),
      ((hi _).add (hi _)).const_mul B,fun ζ t ht => ?_⟩
    have ht' : |t-s| < 1 := by rwa [Metric.mem_ball, Real.dist_eq] at ht
    have hl := largeReg_line (div_nonneg hk zero_le_two) (restrictSmooth σ hσ Z ζ + φ) f ht'
    simp only [add_assoc] at hl
    refine (hb ζ t).trans (mul_le_mul_of_nonneg_left ?_ hB)
    unfold R
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hl (abs_nonneg _)
  exact Jn_integral_le hmu hd hdom 0 hiW (fun ζ => by
    simpa only [U,Jn_smul,Complex.norm_real,Real.norm_eq_abs] using hW ζ)

/-- 引理 9.4。与权 r 相乘并积分后，主项的九阶方向范数只损失 ‖r‖₂ 和逐块常数。 -/
theorem LocalEstimates.weighted_jet
    (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
    (hk : 0 ≤ κ) {i : ℕ} (hz : ∀ z ∈ Z, z.lev = i)
    (K : Activity σ hσ Z) {h B : ℝ} (hh : 0 < h) (hB : 0 ≤ B)
    (hK : fieldNorm h (κ/2) K ≤ ENNReal.ofReal B)
    {r : Sm → ℝ} (hm : Measurable r) (hr : MemLp r 2 M.P)
    (φ f : Field σ hσ Z) (hf : directionNorm σ hσ Z f ≤ h) :
    Jn 9 (fun t : ℝ => ∫ ζ, (r ζ : ℂ) * K (restrictSmooth σ hσ Z ζ + (φ+t • f)) ∂M.P) 0 ≤
      B * (Real.sqrt (∫ ζ, (r ζ)^2 ∂M.P) * Real.sqrt (2^Z.card * largeReg (2*κ) φ)) := by
  have hi := (H.weighted_reg hz hr φ).1.const_mul B
  refine (H.weighted_jet_majorant hk hz K hh hB hK hm hr φ f hf hi ?_).trans ?_
  · intro ζ
    have h₁ := K.line_bound hh hB hK (restrictSmooth σ hσ Z ζ + φ) f hf 0
    simp only [zero_smul,add_zero,add_assoc] at h₁
    exact (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)).trans_eq (by ring)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (H.weighted_reg hz hr φ).2 hB

end
end ConformalPhi4.BMS
