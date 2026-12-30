import ConformalPhi4.WardTransfer

/-! The full mixed jet of a single averaged activity after dilation. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 650000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {y : Blk} {X Y Z : Finset Blk} {p : ℝ}

theorem fieldJet_shrink_le (ho : Odd L) {d : ℝ} (hd : 0 ≤ d)
    (hu : ∀ x ∈ X, up (L := L) x ∈ Z) {f : Field σ hσ X → ℂ}
    (hf : Regular f) (r : ℝ) (φ : Field σ hσ Z) :
    fieldJet r (fun ψ => f (shrinkField ho d hu ψ)) φ ≤
      fieldJet r f (shrinkField ho d hu φ) := by
  obtain ⟨K,rfl⟩ := hf
  let S : Field σ hσ Z →L[ℝ] Field σ hσ X := ⟨_,continuous_shrinkField ho hu d⟩
  have hl : (1:ℝ) ≤ L := by exact_mod_cast ho.pos
  unfold fieldJet activityJet
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ zero_le
  change sharp _ (iteratedFDeriv ℝ i (K.toFun ∘ S) φ) ≤ _
  have hi' : i ≤ 9 := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [S.iteratedFDeriv_comp_right K.smooth φ (by exact_mod_cast hi')]
  refine iSup_le fun u => ?_
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  exact sharp_eval_le _ _ fun j => (direction_shrinkField ho hu d (u j).val).trans
    (mul_le_one₀ (Real.rpow_le_one_of_one_le_of_nonpos hl (neg_nonpos.mpr hd))
      (apply_nonneg _ _) (u j).property)

lemma reg_shrink_le (ho : Odd L) {κ k d : ℝ} (hk : 0 ≤ κ)
    (hr : 2*κ * (L:ℝ)^(1-2*d) ≤ k)
    (hu : ∀ x ∈ X, up (L := L) x ∈ Z) (hx : ∀ x ∈ X, x.lev = 0)
    (hz : ∀ z ∈ Z, z.lev = 1) (φ : Field σ hσ Z) :
    largeReg (2*κ) (shrinkField ho d hu φ) ≤ largeReg k φ := by
  have h := (gradientEnergy_shrink ho hσ hu hx hz d φ).trans
    (mul_le_mul_of_nonneg_left (energy_subset φ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  apply Real.exp_le_exp.mpr
  refine (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 2*κ)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hr
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> simp)

def meanMark (μ : Measure Sm) (w : Activity σ hσ X) (φ : Field σ hσ X) :=
  ∫ ζ, w (restrictSmooth σ hσ X ζ + φ) ∂μ

variable {K₁ K₀ Kv CL A κ κ' c γ G e gbar : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D}
  (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
  (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ') (hh : 0 < activityRadius c gbar)

include H hk ha hh in
theorem LocalEstimates.mean_jet (hx : ∀ l ∈ X, l.lev = 0)
    (w : Activity σ hσ X) (hw : fieldNorm (activityRadius c gbar) κ w ≠ ⊤) :
    let h := activityRadius c gbar
    Regular (meanMark M.P w) ∧ ∀ φ, fieldJet h (meanMark M.P w) φ ≤
      (2:ℝ≥0∞)^X.card * fieldNorm h κ w * ENNReal.ofReal (largeReg (2*κ) φ) := by
  intro h
  have hf := (ENNReal.ofReal_toReal hw).symm.le
  have hd := w.weightedShift_dom hk hh ENNReal.toReal_nonneg hf (μ := M.P)
    (r := fun _ => 1) measurable_const
    (by simp only [abs_one,one_mul]; exact H.largeReg_double hk hx ha)
  refine ⟨H.average_regular hk hx ha w hh ENNReal.toReal_nonneg hf,fun φ => ?_⟩
  let R := restrictSmooth σ hσ X
  let n := (fieldNorm h κ w).toReal
  have hn : 0 ≤ n := ENNReal.toReal_nonneg
  have hreg := H.regulator X 0 hx φ
  have hjet (ζ) : fieldJet h (w.weightedShift (fun _ => 1) ζ) φ ≤
      ENNReal.ofReal (n * largeReg κ (R ζ + φ)) := by
    rw [ENNReal.ofReal_mul hn,show ENNReal.ofReal n = _ from ENNReal.ofReal_toReal hw]
    refine (w.weightedShift_jet _ _ _ _).trans ?_
    rw [abs_one,ENNReal.ofReal_one,one_mul]
    exact fieldJet_le_fieldNorm_mul _ _ _ _
  have hj := hd.average_jet_le (H.traceBound hk hx ha) h φ (hreg.1.const_mul n)
    (fun ζ => mul_nonneg hn (Real.exp_pos _).le) hjet
  simp only [Activity.weightedShift,Activity.smul,one_smul,Activity.shift] at hj
  refine hj.trans ?_
  rw [integral_const_mul]
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hreg.2.2.2.1 hn)).trans_eq ?_
  rw [← mul_assoc,mul_comm n,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat,
    show ENNReal.ofReal n = _ from ENNReal.ofReal_toReal hw]

include H hk ha hh in
theorem LocalEstimates.mean_scaled (ho : Odd L) (hd : 0 ≤ scalingDimension e)
    {k : ℝ} (hr : 2*κ * (L:ℝ)^(1-2*scalingDimension e) ≤ k)
    (hu : ∀ x ∈ X, up (L := L) x ∈ Z) (hx : IsPoly L 0 X) (hz : IsPoly L 1 Z)
    (w : Activity σ hσ X) (hw : fieldNorm (activityRadius c gbar) κ w ≠ ⊤)
    (ht : zeroFieldNorm (referenceRadius L e) w ≠ ⊤) :
    let h := activityRadius c gbar
    let t := referenceRadius L e
    let f := fun φ => meanMark M.P w (shrinkField ho (scalingDimension e) hu φ)
    Regular f ∧ fieldNorm h k f ≤ 2^X.card * fieldNorm h κ w ∧
      zeroFieldNorm t f ≤ ENNReal.ofReal K₀ * 2^X.card *
        (zeroFieldNorm t w + ENNReal.ofReal ((t/h)^9) * fieldNorm h κ w) := by
  intro h t f
  obtain ⟨hf,hb⟩ := H.mean_jet hk ha hh hx.2 w hw
  refine ⟨hf.shrink ho hu _ hd,fieldNorm_le_of_jet fun φ =>
    (fieldJet_shrink_le ho hd hu hf h φ).trans ((hb _).trans
      (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
        (reg_shrink_le ho hk hr hu hx.2 hz.2 φ)) zero_le)),?_⟩
  refine (fieldJet_shrink_le ho hd hu hf t 0).trans ?_
  rw [map_zero]
  have ha₀ := (H.taylorFluctuation _ _ hx w
    (ENNReal.add_ne_top.mpr ⟨ht,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw⟩)).2.2.2
  rw [ENNReal.ofReal_mul' (by positivity : (0:ℝ) ≤ 2^X.card),
    ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat] at ha₀
  exact ha₀

end
end ConformalPhi4.BMS
