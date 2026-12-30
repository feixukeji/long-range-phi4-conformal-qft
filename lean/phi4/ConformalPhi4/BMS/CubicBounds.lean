import ConformalPhi4.BMS.CubicIntegral
import ConformalPhi4.BMS.ContoursPotential
import ConformalPhi4.BMS.Regularity

/-! 对固定背景场，插值多项式各系数仅需逐聚合物的有限可积控制。
多项式增长用任意有限次的涨落点值估计吸收。 -/
open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Order.Interpolation.Cubic
open Flow Flow.FC Tiling Classical Joint
open private Order.Line.joint_majorant Order.Line.large_majorant from ConformalPhi4.BMS.AnalyticProduct
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {n σ L : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} {l : Blk}
  {K₁ K Kᵥ C A κ κ' c G ε d δ η α : ℝ}
  {D : CovarianceData K₁ σ L ε} {M : FluctuationLaw D} {u : StepInput σ hσ}
local notation "V" => Field σ hσ X
local notation "R" => restrictSmooth σ hσ X
local notation "q" => directionNorm σ hσ X

private lemma polynomial (hs : 4 ≤ σ) (ha : 0 < α) (hk : α ≤ κ)
    {f : Sm → ℂ} (hf : Measurable f) {a : ℝ} (ha₀ : 0 ≤ a) (j : ℕ)
    (hb : ∀ ζ, ‖f ζ‖ ≤ a * max 1 (q (R ζ)) ^ j) :
    Dom (regulator σ hσ κ α X) (fun _ => f) := by
  obtain ⟨b,hb',ht⟩ := pointwise_fluctuation_bound j σ hs
  have hκ := ha.trans_le hk
  let B := b * α^(-(j:ℝ)/2)
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨fun _ => differentiable_const _,fun _ => hf,a*(1+B),by positivity,fun _ _ ζ => ?_⟩
  rw [mul_assoc]
  refine (hb ζ).trans (mul_le_mul_of_nonneg_left ?_ ha₀)
  have hr : 1 ≤ regulator σ hσ κ α X ζ := one_le_mul_of_one_le_of_one_le
    (Real.one_le_exp (mul_nonneg (by positivity) (GaussianSquare.grad_nonneg _)))
    (Real.one_le_exp (mul_nonneg ha.le (GaussianSquare.mass_nonneg _)))
  rw [add_mul,one_mul]
  rcases le_total 1 (q (R ζ)) with h|h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_of_le (zero_le_one.trans hr)
      (ht ha (by linarith : α ≤ 3*κ) (R ζ) j le_rfl)
  · rw [max_eq_left h,one_pow]
    exact hr.trans (le_add_of_nonneg_right (mul_nonneg hB (zero_le_one.trans hr)))

private lemma field_dom (hk : 0 < κ) (ha : 0 ≤ α) {f : V → ℂ} {h : ℝ}
    (hf : StepReg.Reg n f) (hb : fieldNorm n h κ f ≠ ⊤) (φ : V) :
    Dom (regulator σ hσ κ α X) (fun _ ζ => f (R ζ + φ)) := by
  let b := (fieldNorm n h κ f).toReal
  have hb' : 0 ≤ b := ENNReal.toReal_nonneg
  refine ⟨fun _ => differentiable_const _,fun _ => StepReg.read_meas hf φ,
    b * largeReg (3*κ) φ,mul_nonneg hb' (Real.exp_pos _).le,fun _ _ ζ => ?_⟩
  rw [mul_assoc]
  exact (Line.field_value hb' (ENNReal.ofReal_toReal hb).symm.le (R ζ + φ)).trans
    (mul_le_mul_of_nonneg_left ((Order.Line.large_majorant hk ha _ _).trans
      (Order.Line.joint_majorant hk α _ _)) hb')

/-- 在活动度本身的半径上估计 `Q`；其六次增长可统一计入第 `n` 次矩。 -/
private lemma q_dom {h : ℝ} (hn : 6 ≤ n) (hh : 0 < h)
    (hs : 4 ≤ σ) (hl : 0 < L) (ha : 0 < α) (hk : α ≤ κ)
    (D : CovarianceData K₁ σ L ε) (u : StepInput σ hσ) (hx : IsPoly L 0 X) (φ : V) :
    Dom (regulator σ hσ κ α X) (fun _ ζ => localQ L 0 u.g D.C u.w (R ζ+φ)) := by
  by_cases h2 : X.card ≤ 2
  swap
  · simp only [localQ,tX_empty (by omega : 3 ≤ X.card),Measure.restrict_empty,integral_zero_measure,
      mul_zero,ite_self]
    exact Dom.zero _
  let B := max 1 (max K₁ u.w.kernelNorm)
  have hB : 1 ≤ B := le_max_left ..
  have hw : u.w.kernelNorm ≤ B := (le_max_right ..).trans (le_max_right ..)
  have hc : QEstimate.CovBound B D.C := fun a ha x hx =>
    (D.shortDistance a ha x hx).1.trans ((le_max_left ..).trans (le_max_right ..))
  have hφ := apply_nonneg q φ
  let a := QEstimate.price n B * ‖u.g‖^2
  have ha' : 0 ≤ a := mul_nonneg (QEstimate.price_pos n hB).le (sq_nonneg _)
  let b := 1+h+q φ
  have hb : 1 ≤ b := by unfold b; linarith
  have hb' := zero_lt_one.trans_le hb
  refine polynomial hs ha hk
    (StepReg.read_meas (StepReg.q_reg n hs hl _ _ _ _ hc D.reflection_C) φ)
    (show 0 ≤ a * b^6 by positivity) n ?_
  intro ζ
  let Z := max 1 (q (R ζ))
  have hz : 1 ≤ Z := le_max_left ..
  have hZ : b ≤ b*Z := le_mul_of_one_le_right hb'.le hz
  have he : q (R ζ + φ) ≤ b*Z := by
    refine (map_add_le_add _ _ _).trans ?_
    unfold b
    rw [add_mul]
    exact add_le_add ((le_max_right ..).trans (le_mul_of_one_le_left (zero_le_one.trans hz)
      (le_add_of_nonneg_right hh.le))) (le_mul_of_one_le_right hφ hz)
  have ht := (QEstimate.local_jets n (trace_bound_uniform hs) hl hx h2 hB hw hc D.reflection_C
    (R ζ+φ) u.g (hb.trans hZ) (h := h) ((show h ≤ b by unfold b; linarith).trans hZ) he).eval
  rw [mul_pow,← mul_assoc] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz hn) (by positivity : 0 ≤ a*b^6))

private lemma diff_dom (hs : 4 ≤ σ) (ha : 0 < α) (hk : α ≤ κ)
    (g m : ℂ) (b b' : ℝ) (φ : Field σ hσ {l}) (j : ℕ) :
    Dom (regulator σ hσ κ α {l})
      (fun _ ζ => diffV g m b b' (restrictSmooth σ hσ {l} ζ) φ ^ j) := by
  let B := max 1 (max |b| |b'|)
  let D := 1 + ‖g‖ + ‖m‖
  have hB : 1 ≤ B := le_max_left ..
  have hD : 0 ≤ D := by unfold D; positivity
  have hg : ‖g‖ ≤ 3 * D := by unfold D; linarith [norm_nonneg g,norm_nonneg m]
  have hm : ‖m‖ ≤ D := le_add_of_nonneg_left (by positivity)
  let a := gapFee B * D * (1 + quart φ)
  have ha' : 0 ≤ a := mul_nonneg
    (mul_nonneg (zero_le_one.trans (gapFee_one hB)) hD)
    (add_nonneg zero_le_one (quart_nn _))
  have hf := StepReg.read_meas (StepReg.potential_reg 0 (trace_bound_uniform hs) g m b) φ
  refine polynomial hs ha hk ((hf.sub_const _).pow_const j) (pow_nonneg ha' j) (5*j) ?_
  intro ζ
  let z := restrictSmooth σ hσ {l} ζ
  let Z := max 1 (directionNorm σ hσ {l} z)
  have hZ : 1 ≤ Z := le_max_left ..
  have hh := (gap_jets (n := 0) hs (by simp : ({l}:Finset Blk).card ≤ 2) hB hD hg hm
    (show |b| ≤ B from (le_max_left ..).trans (le_max_right ..))
    (show |b'| ≤ B from (le_max_right ..).trans (le_max_right ..))
    one_pos hZ one_pos le_rfl (by simpa using hZ) z φ φ (le_max_right ..) (Or.inr rfl)).eval
  rw [neg_diff,norm_neg,one_pow,div_one,one_pow,one_mul,mul_right_comm _ (Z^5)] at hh
  rw [norm_pow,pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hh _

variable (hs : 4 ≤ σ) (ho : Odd L) (ha : 0 < A) (hk : 0 < κ)
  (hk' : κ' ∈ Set.Ioc 0 κ) (he : ε ∈ Set.Ioc (0:ℝ) (1/5)) (hd : d ∈ Set.Ioc (0:ℝ) 1)
  (H : LocalEstimates n K₁ K Kᵥ C A κ κ' c (1/8) G σ L hσ ε d 0 D M)
  (hδ : δ ∈ Set.Icc (0:ℝ) (1/6)) (hu : InStepRange n L A A κ c ε d δ η u)
include hs ho hk hk' he H hδ hu

lemma single_dom (l : Blk) (φ : Field σ hσ {l}) :
    let b := (D.C:E3 → ℝ) 0
    let b' := ctAt L ε D.cov
    Dom (regulator σ hσ κ (fluctuationStrength L ε κ') {l})
      (fun z ζ => single u.g u.m b b' z (restrictSmooth σ hσ {l} ζ) φ) := by
  intro b b'
  let α := fluctuationStrength L ε κ'
  let r := regulator σ hσ κ α {l}
  let T := restrictSmooth σ hσ {l}
  have hα : 0 < α := by have := hk'.1; have := ho.pos; unfold α fluctuationStrength; positivity
  have hα' : α ≤ κ := (fluctuation_strength_bounds ho.pos ⟨he.1,by linarith [he.2]⟩ hk').2
  let v := Complex.exp (-potential Set.univ u.g u.m b' φ)
  let p := fun ζ => diffV u.g 0 b b' (T ζ) φ
  let q' := fun ζ => diffV 0 u.m b b' (T ζ) φ
  let F := localP (hσ := hσ) (l := l) u.g u.m b b'
  have hP : Dom r (fun _ ζ => F (T ζ) φ) := by
    have hp : jointNorm n (activityRadius c d) κ α F ≤ ENNReal.ofReal (C*d^(1/4:ℝ)) := by
      unfold F b b' ctAt
      rw [StepReg.scale_two]
      exact (H.pBound l u.g u.m δ hδ.1 hδ.2 hu.couplings).1
    have hm := StepReg.read_meas (StepReg.potential_reg n (trace_bound_uniform hs) u.g u.m b).neg.exp φ
    refine ⟨fun _ => differentiable_const _,fun _ => hm.sub_const v,
      |C*d^(1/4:ℝ)| * largeReg (3*κ) φ,mul_nonneg (abs_nonneg _) (Real.exp_pos _).le,fun _ _ ζ => ?_⟩
    have hj := (Fluct.jet_size false n (activityRadius c d) κ α F (T ζ) φ).trans
      (mul_le_mul_of_nonneg_right (hp.trans (ENNReal.ofReal_le_ofReal (le_abs_self _))) zero_le)
    have hw := (Line.value_le _ _ _).trans hj
    rw [← ENNReal.ofReal_mul (abs_nonneg _)] at hw
    rw [mul_assoc]
    exact ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg (abs_nonneg _) (Fluct.reg_pos ..).le)).mp hw).trans
      (mul_le_mul_of_nonneg_left (Order.Line.joint_majorant hk α _ _) (abs_nonneg _))
  have h1 : Dom r (fun _ => p) := by simpa only [pow_one] using diff_dom hs hα hα' u.g 0 b b' φ 1
  have h2 := diff_dom hs hα hα' u.g 0 b b' φ 2
  have h3 : Dom r (fun _ => q') := by simpa only [pow_one] using diff_dom hs hα hα' 0 u.m b b' φ 1
  have hS : Dom r (fun _ ζ => v * (-p ζ)) := by
    simpa only [mul_neg,neg_mul,mul_comm _ v] using h1.times (-v)
  have hT : Dom r (fun _ ζ => v * (p ζ^2/2-q' ζ)) := by
    simpa only [p,div_eq_mul_inv,mul_comm _ v] using ((h2.times (2:ℂ)⁻¹).sub h3).times v
  simpa only [pow_one] using!
    ((hS.power 1).add (hT.power 2) |>.add (((hP.sub hS).sub hT).power 3))

include ha hd in
lemma activity_twin (hn : 9 ≤ n) (hc : 0 < c) (φ : V) :
    Twin (regulator σ hσ κ (fluctuationStrength L ε κ') X)
      (fun z ζ => activity L ε D.cov u z X (R ζ) φ)
      (fun z ζ => activity L ε D.cov (bareR u) z X (R ζ) φ)
      (fun ζ => u.R X (R ζ+φ)) := by
  let α := fluctuationStrength L ε κ'
  let r := regulator σ hσ κ α X
  have hα : 0 < α := by have := hk'.1; have := ho.pos; unfold α fluctuationStrength; positivity
  have hα' : α ≤ κ := (fluctuation_strength_bounds ho.pos ⟨he.1,by linarith [he.2]⟩ hk').2
  by_cases hx : IsPoly L 0 X
  swap
  · simp only [activity,bareR,stepInputK,localQ,if_neg hx,hu.support X hx,zero_mul,add_zero,
      sub_zero,mul_zero]
    exact Twin.zero _
  have hQ := StepReg.q_reg (hσ := hσ) (X := X) n hs ho.pos 0 u.g u.w D.C
    (fun a ha y hy => (D.shortDistance a ha y hy).1) D.reflection_C
  have hw := (H.qBound 0 u.g u.m u.w (coupling_widen ha hd hδ.2 hu.couplings) hu.kernels).1
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((le_polymerNorm ho.pos le_rfl hx
    (fun Y => fieldNorm n (activityRadius c d) κ
      (QEstimate.weighted (hσ := hσ) (X := Y) L 0 u.g u.m D.C u.w))).trans hw)
  have hR : StepReg.Reg n (u.R X) := hu.regular X hx
  have hr := field_dom hk hα.le hR (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((le_polymerNorm ho.pos le_rfl hx _).trans hu.activity)) φ
  have hF := field_dom hk hα.le (hQ.mul (StepReg.potential_reg n (trace_bound_uniform hs)
    u.g u.m ((D.C:E3 → ℝ) 0)).neg.exp) hf φ
  have hh : 0 < activityRadius c d := mul_pos hc (Real.rpow_pos_of_pos hd.1 _)
  have hB := (q_dom (by omega : 6 ≤ n) hh hs ho.pos hα hα' D u hx φ).times
    (Complex.exp (-potential Set.univ u.g u.m (ctAt L ε D.cov) φ))
  refine ⟨(hB.power 2).add (((hF.add hr).sub hB).power 3),?_,by simp [activity],by simp [activity],
    _,hr,rfl,?_⟩
  · simpa only [activity,stepInputK,bareR,add_zero] using!
      (hB.power 2).add ((hF.sub hB).power 3)
  · intro z ζ
    simp only [activity,stepInputK,bareR]
    ring

end
end ConformalPhi4.BMS.Order.Interpolation.Cubic
