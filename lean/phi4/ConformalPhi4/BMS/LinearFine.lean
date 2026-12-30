import ConformalPhi4.BMS.LinearJet
import ConformalPhi4.BMS.Local
import ConformalPhi4.BMS.Coefficients

/-! 细聚合物上的平均及普通幂扣除。所有细尺度损失只依赖前置参数。 -/
open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Order.Linear
open Flow Flow.FC Tiling Classical
open private Order.translate_dominated from ConformalPhi4.BMS.TaylorAverage
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

variable {n σ L : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk}
  {K₁ K Kᵥ Cₗ A κ κ' c cmin G ε d p η δ h t r : ℝ}
  {D : CovarianceData K₁ σ L ε} {M : FluctuationLaw D} {u : StepInput σ hσ}
local notation "V" => Field σ hσ X
local notation "q" => directionNorm σ hσ X
local notation "H₀" => activityRadius c d
local notation "T₀" => referenceRadius L ε

def mean (P : Measure Sm) (R : V → ℂ) := averagedR P (restrictSmooth σ hσ X) R
def star (n : ℕ) (h t κ : ℝ) (R : V → ℂ) :=
  zeroFieldNorm n t R + ENNReal.ofReal ((t/h)^n) * fieldNorm n h κ R

structure Setup (n : ℕ) (K₁ K Kᵥ Cₗ A κ κ' c cmin G : ℝ) (σ L : ℕ) (hσ : 2 ≤ σ)
    (ε d p η δ : ℝ) (D : CovarianceData K₁ σ L ε) (M : FluctuationLaw D)
    (u : StepInput σ hσ) : Prop where
  hn : 9 ≤ n
  hs : 4 ≤ σ
  hl : 180 ≤ L
  he : ε ∈ Set.Ioc (0:ℝ) (1/5)
  hd : d ∈ Set.Ioc (0:ℝ) 1
  hc : 0 < cmin
  hcc : cmin ≤ c
  hk : 0 < κ
  hk' : κ' ∈ Set.Ioc 0 κ
  hbudget : 10*κ ≤ GaussianSquare.budget K₁ σ
  hK : 0 < K
  hG : 0 < G
  h₁ : 0 < K₁
  hg : ‖u.g‖ ≤ 3*d
  hm : ‖u.m‖ ≤ d
  hcoup : InCouplingRange A d (1/6) u.g u.m
  hh : 1 ≤ activityRadius c d
  ht : 1 ≤ referenceRadius L ε
  h₄ : d*(activityRadius c d)^4 ≤ 1
  ht₄ : d*(referenceRadius L ε)^4 ≤ 1
  localEst : LocalEstimates n K₁ K Kᵥ Cₗ A κ κ' c (1/8) G σ L hσ ε d p D M
  input : InStepRange n L A A κ c ε d δ η u

variable (B : Setup n K₁ K Kᵥ Cₗ A κ κ' c cmin G σ L hσ ε d p η δ D M u)

def fineFee (n : ℕ) (K : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((n:ℝ)+1+K)
def polyFee (n : ℕ) (K₁ : ℝ) : ℝ≥0∞ := ENNReal.ofReal (price n * Readout.cost K₁)
def subFee (n : ℕ) (K₁ cmin G : ℝ) : ℝ≥0∞ :=
  1 + polyFee n K₁ * (1 + ENNReal.ofReal (Projection.growth cmin G 4)) * 2^8

lemma fineFee_fin : fineFee n K ≠ ⊤ := ENNReal.ofReal_ne_top
lemma subFee_fin : subFee n K₁ cmin G ≠ ⊤ := by unfold subFee polyFee; finiteness
lemma subFee_ge : 1 ≤ subFee n K₁ cmin G := le_self_add

private lemma translate {P : Measure Sm} (R : Activity n σ hσ X) (T : TraceBound σ hσ X)
    (hh : 0 < h) (hk : 0 < κ) (hf : fieldNorm n h κ R ≠ ⊤)
    (hi : Integrable (fun ζ => largeReg (2*κ) (restrictSmooth σ hσ X ζ)) P)
    (φ : V) (hi' : Integrable (fun ζ => largeReg κ (restrictSmooth σ hσ X ζ + φ)) P)
    (hb : (∫ ζ, largeReg κ (restrictSmooth σ hσ X ζ + φ) ∂P) ≤ 2^X.card * largeReg (2*κ) φ) :
    fieldJet n h (mean P R) φ ≤
      (n+1:ℝ≥0∞) * (fieldNorm n h κ R * (2^X.card * ENNReal.ofReal (largeReg (2*κ) φ))) := by
  have J := Order.translate_dominated R T hh hk.le hf hi
  have hw : Fluct.WeakJets P n (fun ζ ψ => R (restrictSmooth σ hσ X ζ + ψ)) := by
    refine ⟨J.smooth,fun x => ?_,J.bound⟩
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => V) ℂ Fin.elim0
    have hm := ev.continuous.comp_aestronglyMeasurable (J.meas 0 (Nat.zero_le n) x)
    change AEStronglyMeasurable (fun ζ => iteratedFDeriv ℝ 0
      (fun ψ => R (restrictSmooth σ hσ X ζ+ψ)) x Fin.elim0) P at hm
    simpa only [iteratedFDeriv_zero_apply] using hm
  refine (Fluct.average_bound hw hh φ hf hi' (fun _ => (Real.exp_pos _).le) ?_).trans ?_
  · intro ζ
    unfold fieldJet
    simp only [iteratedFDeriv_comp_add_left]
    exact (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      ENNReal.ofReal_ne_top).mp (le_iSup (fun ψ =>
      fieldJet n h R ψ / ENNReal.ofReal (largeReg κ ψ)) (restrictSmooth σ hσ X ζ + φ))
  · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((ENNReal.ofReal_le_ofReal hb).trans_eq ?_) zero_le) zero_le
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]

def AvgBounds (n : ℕ) (h t κ : ℝ) (f : V → ℂ) (U W : ℝ≥0∞) : Prop :=
  ContDiff ℝ n f ∧ U ≠ ⊤ ∧ W ≠ ⊤ ∧
  (∀ φ, fieldJet n h f φ ≤ U * ENNReal.ofReal (largeReg (2*κ) φ)) ∧ zeroFieldNorm n t f ≤ W

namespace Setup
include B

lemma finite (hx : IsPoly L 0 X) :
    fieldNorm n H₀ κ (u.R X) ≠ ⊤ ∧ star n H₀ T₀ κ (u.R X) ≠ ⊤ := by
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((le_polymerNorm (by have := B.hl; omega) le_rfl hx _).trans B.input.activity)
  have hf' := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((le_polymerNorm (by have := B.hl; omega) le_rfl hx _).trans B.input.zeroActivity)
  exact ⟨hf,ENNReal.add_ne_top.mpr ⟨hf',ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf⟩⟩

lemma avg (hx : IsPoly L 0 X) :
    AvgBounds n H₀ T₀ κ (mean M.P (u.R X))
      (fineFee n K * 2^X.card * fieldNorm n H₀ κ (u.R X))
      (fineFee n K * 2^X.card * star n H₀ T₀ κ (u.R X)) := by
  have hf := B.finite hx
  obtain ⟨R,hR⟩ := B.input.regular X hx
  rw [← hR] at hf ⊢
  have hv := B.localEst.taylorFluctuation 0 X hx R hf.2
  have hc : fineFee n K * 2^X.card ≠ ⊤ :=
    ENNReal.mul_ne_top fineFee_fin (by finiteness)
  have hfee : fineFee n K = (n+1:ℝ≥0∞) + ENNReal.ofReal K := by
    rw [fineFee,ENNReal.ofReal_add (by positivity) B.hK.le,ENNReal.ofReal_add
      (Nat.cast_nonneg _) zero_le_one,ENNReal.ofReal_natCast,ENNReal.ofReal_one]
  refine ⟨hv.2.1,ENNReal.mul_ne_top hc hf.1,ENNReal.mul_ne_top hc hf.2,?_,hv.2.2.2.trans ?_⟩
  · intro φ
    have hr := B.localEst.regulator X 0 hx.2 φ
    have hi : Integrable (fun ζ => largeReg (2*κ) (restrictSmooth σ hσ X ζ)) M.P := by
      have hk := B.hk
      simpa only [add_zero] using (regulator_bound B.h₁ (by positivity : 0 < 2*κ)
        (by linarith [B.hbudget]) (show κ' ∈ Set.Ioc 0 (2*κ) from
          ⟨B.hk'.1,by linarith [B.hk'.2]⟩) (by have := B.hl; omega)
        B.he.1 M hx.2 (0 : V)).1
    refine (translate R (trace_bound_uniform B.hs) (zero_lt_one.trans_le B.hh) B.hk
      hf.1 hi φ hr.1 hr.2.2.2.1).trans ?_
    rw [hfee,mul_left_comm (fieldNorm ..),← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right le_self_add zero_le) zero_le) zero_le
  · rw [hfee,ENNReal.ofReal_mul' (by positivity),ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le_add_self zero_le) zero_le

end Setup

def adjusted (L : ℕ) (ε : ℝ) (D : Cov) (P : Measure Sm) (u : StepInput σ hσ)
    (X : Finset Blk) (φ : Field σ hσ X) :=
  mean P (u.R X) φ - poly (stepRCoef L ε D P u X) φ *
    Complex.exp (-Projection.tilde L ε D u.g u.m φ)

namespace Setup
include B

omit B in
lemma ct_eq : ctAt L ε D.cov = (L:ℝ)^(-(3-ε)/2) * D.cov.Cp 0 := by
  unfold ctAt scalingDimension
  rw [show -(2*((3-ε)/4)) = -(3-ε)/2 by ring]

lemma poly_cost (hx : IsPoly L 0 X) (h8 : X.card ≤ 8)
    (hr : 1 ≤ r) (hr' : d*r^4 ≤ 1)
    {U : ℝ≥0∞} (hu : U ≠ ⊤) (hf : zeroFieldNorm n r (mean M.P (u.R X)) ≤ U)
    (φ : V) :
    let a := stepRCoef L ε D.cov M.P u X
    ContDiff ℝ n (poly (hσ := hσ) (X := X) a) ∧
    fieldJet n r (poly a) φ ≤ polyFee n K₁ * U * ENNReal.ofReal ((q φ/r + 1)^4) := by
  have hl : 1 ≤ L := by have := B.hl; omega
  have hb := (local_variances hl (show ε ∈ Set.Ioc (0:ℝ) 1 from
    ⟨B.he.1,by linarith [B.he.2]⟩) D le_rfl).2.1
  have he := Readout.bound B.hn hl hx h8 B.h₁ hb B.hg B.hm hr hr' ENNReal.toReal_nonneg
    (B.avg hx).1 (hf.trans_eq (ENNReal.ofReal_toReal hu).symm)
  intro a
  obtain ⟨hs,hj⟩ := poly_jet n (trace_bound_uniform B.hs) h8 hr
    (show Coeff r (Readout.cost K₁ * U.toReal) a from he) φ
  refine ⟨hs,hj.trans_eq ?_⟩
  have := price_pos n
  have := Readout.cost_pos B.h₁
  rw [polyFee,← mul_assoc,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity : 0 ≤ price n * Readout.cost K₁),ENNReal.ofReal_toReal hu]

lemma weighted (hx : IsPoly L 0 X) (h8 : X.card ≤ 8) (φ : V) :
    ENNReal.ofReal ((q φ/H₀ + 1)^4) *
      fieldJet n H₀ (fun ψ => Complex.exp (-Projection.tilde L ε D.cov u.g u.m ψ)) φ ≤
      (1 + ENNReal.ofReal (Projection.growth cmin G 4)) * 2^8 *
        ENNReal.ofReal (largeReg (2*κ) φ) := by
  let Q := quarticOn (blockRegion X) φ
  have hq : 0 ≤ Q := sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
  have hκ := B.hk
  have hd := B.hd.1
  have hh := B.hc.trans_le B.hcc
  have h₁ := GaussianSquare.grad_nonneg φ
  have ha : 1 ≤ Real.exp (1/8*d*Q) * largeReg κ φ :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
      (Real.one_le_exp (by positivity))
  have hvol : (1/2:ℝ≥0∞) ≤ volume (blockRegion X \ ∅) := by
    simpa [scaledRegion] using scaled_volume_ge (L := 4) (by decide) hx.1.1 (W := ∅) (by simp)
  have hu := B.localEst.pointwiseField _ _ hx h8 ∅ MeasurableSet.empty (Set.empty_subset _)
    hvol φ 4 (by have := B.hn; omega)
  rw [Set.sdiff_empty,mul_assoc _ (Real.exp _) (largeReg _ _)] at hu
  have hd' := apply_nonneg q φ
  have hg := Projection.growth_bound hd hh ha hd' hu
  have hmon : Projection.growth c G 4 ≤ Projection.growth cmin G 4 := by
    have := B.hc
    unfold Projection.growth
    gcongr
    exact B.hcc
  have hg' := hg.trans (mul_le_mul_of_nonneg_right hmon (zero_le_one.trans ha))
  have hv := (B.localEst.stability X 0 hx.2 (blockRegion X) (region_meas _)
    Set.Subset.rfl _ _ B.hcoup).2.1 φ
  unfold Projection.tilde
  rw [ct_eq,← potential_full]
  refine (mul_le_mul (ENNReal.ofReal_le_ofReal hg') hv.1 zero_le zero_le).trans ?_
  have hpos := Projection.growth_pos B.hc G 4
  rw [← mul_assoc (Projection.growth ..)]
  refine (Projection.absorption hpos.le hd hq _ φ).trans ?_
  have hn : positiveBlocks X (blockRegion X) ≤ 8 := (card_filter_le _ _).trans h8
  refine mul_le_mul (mul_le_mul le_add_self (pow_le_pow_right₀ (by norm_num) hn)
    zero_le zero_le) (ENNReal.ofReal_le_ofReal ?_) zero_le zero_le
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) h₁)

lemma fine (hx : IsPoly L 0 X) (h8 : X.card ≤ 8) :
    let f := adjusted L ε D.cov M.P u X
    let a := fineFee n K * 2^X.card
    let b := subFee n K₁ cmin G
    AvgBounds n H₀ T₀ κ f (b * (a * fieldNorm n H₀ κ (u.R X)))
      (b * (a * star n H₀ T₀ κ (u.R X))) ∧
    (∀ v, f (-v) = f v) ∧ Projection.flat (bar X) f := by
  let a := stepRCoef L ε D.cov M.P u X
  let v := Projection.tilde (hσ := hσ) (X := X) L ε D.cov u.g u.m
  let F := mean M.P (u.R X)
  let U := fineFee n K * 2^X.card * fieldNorm n H₀ κ (u.R X)
  let W := fineFee n K * 2^X.card * star n H₀ T₀ κ (u.R X)
  obtain ⟨hF,hU,hW,hj,hz⟩ := B.avg hx
  have h₀ : zeroFieldNorm n H₀ F ≤ U := (hj 0).trans_eq (by
    rw [Projection.zero_reg,ENNReal.ofReal_one,mul_one])
  have hp := B.poly_cost hx h8 B.hh B.h₄ hU h₀
  have hv : ContDiff ℝ n (fun ψ => Complex.exp (-v ψ)) :=
    QEstimate.exp_smooth n (trace_bound_uniform B.hs) _ _ _
  have ha : ContDiff ℝ n (poly (hσ := hσ) (X := X) a) := (hp 0).1
  have h9 : (9:WithTop ℕ∞) ≤ n := by exact_mod_cast B.hn
  have hF' : ContDiff ℝ 9 F := hF.of_le h9
  have hv' := (ha.mul hv).of_le h9
  have hFneg (ψ : V) : F (-ψ) = F ψ := by
    unfold F mean averagedR
    rw [M.integral_flip]
    simp only [map_neg,← neg_add,B.input.symmetry.even X hx]
  refine ⟨⟨hF.sub (ha.mul hv),ENNReal.mul_ne_top subFee_fin hU,
    ENNReal.mul_ne_top subFee_fin hW,?_,?_⟩,?_,?_⟩
  · intro φ
    refine (jet_sub hF (ha.mul hv) _ φ).trans ((add_le_add (hj φ)
      ((Fluct.jet_mul (zero_le_one.trans B.hh) ha hv φ).trans
        (mul_le_mul_of_nonneg_right (hp φ).2 zero_le))).trans ?_)
    rw [subFee,add_mul,one_mul,add_mul]
    refine add_le_add le_rfl ?_
    rw [mul_assoc (polyFee .. * _)]
    refine (mul_le_mul_of_nonneg_left (B.weighted hx h8 φ) zero_le).trans_eq ?_
    ring
  · have ht := (B.poly_cost hx h8 B.ht B.ht₄ hW hz 0).2
    rw [map_zero,zero_div,zero_add,one_pow,ENNReal.ofReal_one,mul_one] at ht
    have hv₀ : fieldJet n T₀ (fun ψ => Complex.exp (-v ψ)) 0 ≤ 2^8 := by
      unfold v Projection.tilde
      rw [ct_eq,← potential_full]
      exact ((B.localEst.stability X 0 hx.2 (blockRegion X) (region_meas _)
        Set.Subset.rfl _ _ B.hcoup).2.1 0).2.trans
        (pow_le_pow_right₀ (by norm_num) ((card_filter_le _ _).trans h8))
    refine (jet_sub hF (ha.mul hv) _ 0).trans ((add_le_add hz
      ((Fluct.jet_mul (zero_le_one.trans B.ht) ha hv 0).trans
        (mul_le_mul ht hv₀ zero_le zero_le))).trans ?_)
    rw [subFee,add_mul,one_mul]
    refine add_le_add le_rfl ?_
    rw [mul_right_comm (polyFee ..) _ ((2:ℝ≥0∞)^8)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right zero_le le_self_add) zero_le) zero_le
  · intro ψ
    unfold adjusted Projection.tilde
    rw [show mean M.P (u.R X) (-ψ) = _ from hFneg ψ,poly_even,potential_neg MeasurableSet.univ]
  · have he : a = extract X u.g u.m (ctAt L ε D.cov) F := by
      rw [ct_eq]
      exact extract_eq _ _ _ hF'
    have hev : v = poly (wick u.g u.m (ctAt L ε D.cov)) := wick_eq ..
    change Projection.flat (bar X) (fun ψ => F ψ - poly a ψ * Complex.exp (-v ψ))
    rw [he,hev]
    refine matched hx.1.1 _ _ _ hF' ?_
    rw [he,hev] at hv'
    exact hv'

end Setup

end
end ConformalPhi4.BMS.Order.Linear
