import ConformalPhi4.WardWeightDisk
import ConformalPhi4.BMSExtractionSymmetry

/-! Remove the constant part of the extraction in the complex disk,
then apply the one-variable bound to the actual next potential. -/
open MeasureTheory Finset Filter
open scoped ENNReal
namespace ConformalPhi4.BMS
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 950000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {K₁ e : ℝ} {D : CovarianceData K₁ σ L e}
  {X : Finset Blk} {h t κ d : ℝ} {q : Option ℝ}
namespace Weights
variable {K₀ Kv CL A κ' c G gbar p cL es er η δ : ℝ} {M : FluctuationLaw D}
  {ho : Odd L} {u : StepInput σ hσ} {l : Blk}
  (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c (1/8) G σ L hσ e gbar p D M)
  (S : StepEstimates K₁ K₀ CL A κ κ' c cL es er σ L hσ ho e gbar p η D M)
  (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ')
  (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/6) (hu : InStepRange L A A κ c e gbar δ η u)
  (hl : l.lev = 1)

def next (M : FluctuationLaw D) (u : StepInput σ hσ) :=
  nextCouplings L (scalingDimension e) D.cov u.g u.m (stepRCoef L e D.cov M.P u)

def nextV (M : FluctuationLaw D) (u : StepInput σ hσ) (φ : Field σ hσ X) :=
  potential Set.univ (next M u).1 (next M u).2 ((D.Cp : E3 → ℝ) 0) φ

def gap (M : FluctuationLaw D) (u : StepInput σ hσ) (φ : Field σ hσ X) :=
  Complex.exp (-nextV M u φ) - Complex.exp (-Projection.coarse L e D.cov u.g u.m φ)

lemma disk_bounds {R a : ℝ} (hd : 0 < d) (hr : 1 ≤ d * R)
    (hv : 2 * a ≤ d * Real.log 2) {z b : ℂ} (hz : z ∈ lineDisk d) (hb : ‖b‖ ≤ a) :
    ‖-z‖ ≤ 2 * R ∧ ‖Complex.exp (-(z*b))‖ ≤ 2 := by
  change ‖z‖ * d < 3/2 at hz
  constructor
  · rw [norm_neg]; exact le_of_mul_le_mul_left (by nlinarith) hd
  rw [Complex.norm_exp,← Real.exp_log (by norm_num : (0:ℝ) < 2),Real.exp_le_exp]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_neg,norm_mul]
  have h₁ := mul_le_mul_of_nonneg_left hv (norm_nonneg z)
  have h₂ := mul_le_mul_of_nonneg_right hz.le (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  refine (mul_le_mul_of_nonneg_left hb (norm_nonneg z)).trans ?_
  linarith only [h₁,h₂,Real.log_pos (by norm_num : (1:ℝ)<2)]

include H hu hl in
theorem actual {ho : Odd L} (φ : Field σ hσ {l}) :
    nextV M u φ = coarsePotential L e D.cov u.g u.m φ -
      ∑ W ∈ sm L l, stepF₁ L e D.cov M.P u W l φ :=
  potential_nextCouplings H ho u hu hl φ

include H hk ha hu hl in
theorem change (ho : Odd L) {R : ℝ}
    (hd : 0 < d) (hd' : d ≤ 1/2) (hr : 1 ≤ d*R)
    (hv : 2 * (CL*gbar^2) ≤ d * Real.log 2)
    (hv' : ‖∑ W ∈ sm L l, stepF₀ L e D.cov M.P u W l‖ ≤ CL*gbar^2)
    (he : ExtractionStable L e R D.cov u.g u.m (stepF₀ L e D.cov M.P u)
      (stepF₁ L e D.cov M.P u) (fun _ => localCost h q)) :
    localCost h q (gap (X := {l}) M u) ≤ ENNReal.ofReal (32*d) := by
  let V := nextV (X := {l}) M u
  let U := coarsePotential (l := l) (hσ := hσ) L e D.cov u.g u.m
  let b := ∑ W ∈ sm L l, stepF₀ L e D.cov M.P u W l
  let B := H.traceBound hk (Z := {l}) (i := 1) (by simpa using hl) ha
  have hU : Regular U := B.potential_regular MeasurableSet.univ _ _ _
  have hV : Regular V := B.potential_regular MeasurableSet.univ _ _ _
  refine path_cost hU hV hd hd' ?_
  intro z hz
  obtain ⟨hr',hv₀⟩ := disk_bounds hd hr hv hz hv'
  let F := fun φ : Field σ hσ {l} => Complex.exp (-U φ -
    ∑ W ∈ sm L l, -z * (stepF₀ L e D.cov M.P u W l + stepF₁ L e D.cov M.P u W l φ))
  have hf : Regular F := (hU.neg.sub (Regular.sum _ fun W _ => (Regular.const _).mul
    ((Regular.const _).add (B.extract_regular D ho _ _ _)))).exp
  have h₁ : localCost h q F ≤ 4 := (he l hl).2 (fun _ => -z) (fun _ _ => hr')
  have h₂ : path U V z = fun φ => Complex.exp (-(z*b)) * F φ := by
    funext φ
    have he' : V φ = U φ - ∑ W ∈ sm L l, stepF₁ L e D.cov M.P u W l φ :=
      actual H hu hl (ho := ho) φ
    rw [path,he']
    unfold F b
    rw [← Complex.exp_add,← mul_sum,sum_add_distrib]
    congr 1
    ring
  change localCost h q (path U V z) ≤ 8
  rw [h₂]
  refine (localCost_const hf _).trans ((mul_le_mul (ENNReal.ofReal_le_ofReal hv₀) h₁
    zero_le zero_le).trans_eq ?_)
  norm_num


def factor (CL cL : ℝ) := cL⁻¹ + 2*|CL| / Real.log 2

lemma factor_bounds (CL : ℝ) (hc : 0 < cL) :
    0 < factor CL cL ∧ 1 ≤ factor CL cL * cL ∧ 2*CL ≤ factor CL cL * Real.log 2 := by
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold factor
  refine ⟨by positivity,?_,?_⟩
  · rw [add_mul,inv_mul_cancel₀ hc.ne']
    exact le_add_of_nonneg_right (by positivity)
  · rw [add_mul,div_mul_cancel₀ _ hp.ne']
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two).trans
      (le_add_of_nonneg_left (by positivity))

include H S hk ha hδ hδ' hu hl in
theorem estimates (hc : 0 < cL) (hg : 0 < gbar) (hg' : gbar ≤ 1)
    (hs : factor CL cL * gbar ≤ 1/2) :
    let f := gap (X := {l}) M u
    fieldNorm (activityRadius c gbar) κ f ≤ ENNReal.ofReal (32 * (factor CL cL * gbar)) ∧
    zeroFieldNorm (referenceRadius L e) f ≤ ENNReal.ofReal (32 * (factor CL cL * gbar^2)) := by
  obtain ⟨_,_,hF,hT⟩ := S.extractionStability δ u hδ hδ' hu
  have hv := (S.stepCoefficients δ u hδ hδ' hu).2.2.2 l hl
  obtain ⟨h₀,h₁,h₂⟩ := factor_bounds CL hc
  have hd := mul_pos h₀ hg
  have ht := mul_pos h₀ (pow_pos hg 2)
  have h₃ : 1 ≤ factor CL cL * gbar * (cL*gbar⁻¹) := by
    convert h₁ using 1; field_simp
  have h₄ : 1 ≤ factor CL cL * gbar^2 * (cL*(gbar^2)⁻¹) := by
    convert h₁ using 1; field_simp
  have h₅ : 2 * (CL*gbar^2) ≤ factor CL cL * gbar^2 * Real.log 2 := by
    linarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg gbar)]
  have h₆ := mul_le_mul_of_nonneg_left (pow_le_of_le_one hg.le hg' (by decide : 2 ≠ 0)) h₀.le
  have h₇ := h₅.trans (mul_le_mul_of_nonneg_right h₆ (Real.log_pos (by norm_num : (1:ℝ)<2)).le)
  exact ⟨change (h := activityRadius c gbar) (q := some κ) H hk ha hu hl ho hd hs h₃ h₇ hv hF,
    change (h := referenceRadius L e) (q := none) H hk ha hu hl ho ht (h₆.trans hs) h₄ h₅ hv hT⟩

end Weights
end
end ConformalPhi4.BMS
