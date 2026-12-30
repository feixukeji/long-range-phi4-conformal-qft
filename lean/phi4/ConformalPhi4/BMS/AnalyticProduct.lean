import ConformalPhi4.BMS.AnalyticExtraction
import ConformalPhi4.BMS.Fluctuation
import ConformalPhi4.WardBlockHolomorphic

/-! 相容族的逐场全纯性。对给定粗场，所有占据分量的外场都已固定；
一次对占据集上的调节子积分给出复参数无关的支配。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Order.Line
open Flow Flow.FC Tiling Classical Joint Polymer Reblock Extraction
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000
variable {n σ L : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}
    {K₁ K Kᵥ C A κ κ' c G ε d δ η : ℝ}
    {D : CovarianceData K₁ σ L ε} {M : FluctuationLaw D}
    {u v : StepInput σ hσ} {U : Set ℂ}
local notation "V" => Field σ hσ X

lemma integral_diff {P : Measure Sm} {f : ℂ → Sm → ℂ} {z : ℂ}
    (hU : IsOpen U) (hz : z ∈ U) (hf : ∀ ζ, Differentiable ℂ (fun w => f w ζ))
    (hm : ∀ w ∈ U, Measurable (f w)) {b : Sm → ℝ} (hb : Integrable b P)
    (hle : ∀ w ∈ U, ∀ ζ, ‖f w ζ‖ ≤ b ζ) :
    DifferentiableAt ℂ (fun w => ∫ ζ, f w ζ ∂P) z := by
  obtain ⟨R,hR,hsub⟩ := Metric.isOpen_iff.mp hU z hz
  let r : ℂ := ((R/4 : ℝ) : ℂ)
  have hr : ‖r‖ = R/4 := by rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have hr' : r ≠ 0 := norm_pos_iff.mp (hr.symm ▸ (by positivity : 0 < R/4))
  have hu (y : ℂ) (hy : ‖y‖ ≤ 2) : z+r*y ∈ U := by
    apply hsub
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,hr]
    nlinarith
  let g := fun ζ y => f (z+r*y) ζ
  have hg := Volume.differentiable_integral_unit (G := g)
    (fun ζ => (hf ζ).comp (show Differentiable ℂ (fun y => z+r*y) by fun_prop))
    (fun y hy => hm _ (hu y hy)) hb
    (ae_of_all _ fun ζ y hy => hle _ (hu y hy) ζ) 0 (Metric.mem_closedBall_self zero_le_one)
  have eq : (fun w => ∫ ζ, f w ζ ∂P) =
      (fun y => ∫ ζ, g ζ y ∂P) ∘ (fun w => (w-z)/r) := by
    funext w
    simp only [Function.comp_apply,g,mul_div_cancel₀ _ hr',add_sub_cancel]
  rw [eq]
  exact DifferentiableAt.comp z (by simpa only [sub_self,zero_div] using hg) (by fun_prop)

lemma value_le (f : V → ℂ) (h : ℝ) (x : V) :
    ENNReal.ofReal ‖f x‖ ≤ fieldJet n h f x := by
  have ht := single_le_sum (f := fun j => ENNReal.ofReal (h^j/j.factorial) *
    sharp (directionNorm σ hσ X) (iteratedFDeriv ℝ j f x)) (fun _ _ => zero_le)
    (mem_range.mpr (Nat.zero_lt_succ n))
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,ENNReal.ofReal_one,one_mul] at ht
  have he := sharp_eval_le (p := directionNorm σ hσ X) (iteratedFDeriv ℝ 0 f x)
    Fin.elim0 (fun i => Fin.elim0 i)
  rw [iteratedFDeriv_zero_apply] at he
  exact he.trans ht

lemma field_value {f : V → ℂ} {h b : ℝ} (hb : 0 ≤ b)
    (hf : fieldNorm n h κ f ≤ ENNReal.ofReal b) (φ : V) :
    ‖f φ‖ ≤ b * largeReg κ φ := by
  have hp : 0 < largeReg κ φ := Real.exp_pos _
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hb hp.le),ENNReal.ofReal_mul hb]
  exact (value_le f h φ).trans ((ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top).mp ((le_iSup (fun ψ => fieldJet n h f ψ /
      ENNReal.ofReal (largeReg κ ψ)) φ).trans hf))

def Controlled (U : Set ℂ) (σ : ℕ) (hσ : 2 ≤ σ) (X : Finset Blk)
    (κ α : ℝ) (f : ℂ → Sm → ℂ) : Prop :=
  (∀ ζ, Differentiable ℂ (fun z => f z ζ)) ∧ (∀ z ∈ U, Measurable (f z)) ∧
    ∃ b : ℝ, 0 ≤ b ∧ ∀ z ∈ U, ∀ ζ, ‖f z ζ‖ ≤ b * fluctReg (3*κ) α (restrictSmooth σ hσ X ζ)

lemma controlled_zero (U : Set ℂ) (σ : ℕ) (hσ : 2 ≤ σ) (X : Finset Blk) (κ α : ℝ) :
    Controlled U σ hσ X κ α (fun _ _ => 0) :=
  ⟨fun _ => differentiable_const _,fun _ _ => measurable_const,0,le_rfl,by simp⟩

local instance lineBlockMeas (x : Blk) : MeasurableSpace (BlockL2 x) := borel _
local instance lineBlockBorel (x : Blk) : BorelSpace (BlockL2 x) := ⟨rfl⟩
local instance lineBlockCountable (x : Blk) : SecondCountableTopology (BlockL2 x) :=
  Lp.SecondCountableTopology

private lemma joint_majorant (hk : 0 < κ) (α : ℝ) (ζ φ : V) :
    jointReg κ α ζ φ ≤ largeReg (3*κ) φ * fluctReg (3*κ) α ζ := by
  simp only [jointReg,fluctReg,largeReg,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (GaussianSquare.grad_add ζ φ) hk.le]

private lemma large_majorant (hk : 0 < κ) {α : ℝ} (ha : 0 ≤ α) (ζ φ : V) :
    largeReg κ (ζ+φ) ≤ jointReg κ α ζ φ := by
  simp only [jointReg,fluctReg,largeReg,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_nonneg hk.le (GaussianSquare.grad_nonneg φ),
    mul_nonneg hk.le (GaussianSquare.grad_nonneg ζ),mul_nonneg ha (GaussianSquare.mass_nonneg ζ)]

variable (hs : 4 ≤ σ) (hl : 0 < L) (hk : 0 < κ)
    (ha : 0 < A) (hC : 0 < C) (hd : d ∈ Set.Ioc (0:ℝ) 1)
    (H : LocalEstimates n K₁ K Kᵥ C A κ κ' c (1/8) G σ L hσ ε d 0 D M)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/6)
    (hu : ∀ z ∈ U, InStepRange n L A A κ c ε d δ η (affineInput u v z))

include hs hl hk ha hC hd H hδ' hu in
theorem k_controlled (hα : 0 ≤ fluctuationStrength L ε κ') (hx : IsPoly L 0 X) (φ : V) :
    Controlled U σ hσ X κ (fluctuationStrength L ε κ')
      (fun z ζ => stepInputK L 0 D.C (affineInput u v z) X (restrictSmooth σ hσ X ζ + φ)) := by
  let α := fluctuationStrength L ε κ'
  have hp := hd.1
  refine ⟨fun ζ => input_entire D hs hl hx u v _,?_,?_⟩
  · intro z hz
    let r := affineInput u v z
    obtain ⟨R,hR⟩ := (hu z hz).regular X hx
    let B := max 1 (max K₁ A)
    have hb : K₁ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
    obtain ⟨Q,hQ⟩ := localQ_activity n σ hs (X := X) (i := 0) hl r.g
      (B := B) (le_max_left _ _) ((hu z hz).kernels.trans ((le_max_right _ _).trans (le_max_right _ _)))
      (D := D.C) (fun a h x hx => (D.shortDistance a h x hx).1.trans hb) D.reflection_C
    have hq : Continuous (localQ (X := X) (hσ := hσ) L 0 r.g D.C r.w) :=
      hQ ▸ Q.smooth.continuous
    have hr : Continuous (r.R X) := hR ▸ R.smooth.continuous
    have hw : Continuous (stepInputK L 0 D.C r X) := (hq.mul
      (QEstimate.exp_smooth n (trace_bound_uniform hs) r.g r.m ((D.C:E3 → ℝ) 0)).continuous).add hr
    exact hw.measurable.comp ((restrictSmooth_measurable σ hσ X).add_const φ)
  · let b := C*d^(1/2:ℝ) + A*d^(3/4-η)
    have hb : 0 ≤ b := by unfold b; positivity
    refine ⟨b * largeReg (3*κ) φ,mul_nonneg hb (Real.exp_pos _).le,fun z hz ζ => ?_⟩
    let r := affineInput u v z
    let ψ := restrictSmooth σ hσ X ζ + φ
    have hv := hu z hz
    have q := (H.qBound 0 r.g r.m r.w (coupling_widen ha hd hδ' hv.couplings) hv.kernels).1
    have hq := field_value (by positivity : 0 ≤ C*d^(1/2:ℝ))
      ((le_polymerNorm hl le_rfl hx _).trans q) ψ
    have hr := field_value (by positivity : 0 ≤ A*d^(3/4-η))
      ((le_polymerNorm hl le_rfl hx _).trans hv.activity) ψ
    refine (norm_add_le _ _).trans ((add_le_add hq hr).trans ?_)
    rw [← add_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((large_majorant hk hα _ φ).trans
      (joint_majorant hk α _ φ)) hb

include hs hk hC hd H hδ hδ' hu in
theorem p_controlled (l : Blk) (φ : Field σ hσ {l}) :
    Controlled U σ hσ {l} κ (fluctuationStrength L ε κ')
      (fun z ζ => localP (affineInput u v z).g (affineInput u v z).m ((D.C:E3 → ℝ) 0)
        (ctAt L ε D.cov) (restrictSmooth σ hσ {l} ζ) φ) := by
  have hp := hd.1
  refine ⟨?_,?_,C*d^(1/4:ℝ) * largeReg (3*κ) φ,
    mul_nonneg (by positivity) (Real.exp_pos _).le,?_⟩
  · intro ζ z
    unfold localP
    exact (potential_parameter _ _ _ _ (by simp only [affineInput]; fun_prop)
      (by simp only [affineInput]; fun_prop)).neg.cexp.sub
        (potential_parameter _ _ _ _ (by simp only [affineInput]; fun_prop)
          (by simp only [affineInput]; fun_prop)).neg.cexp
  · intro z _
    exact ((QEstimate.exp_smooth n (trace_bound_uniform hs) _ _ _).continuous.measurable.comp
      ((restrictSmooth_measurable σ hσ {l}).add_const φ)).sub_const _
  · intro z hz ζ
    let r := affineInput u v z
    let α := fluctuationStrength L ε κ'
    let Z := restrictSmooth σ hσ {l} ζ
    let f := localP (σ := σ) (hσ := hσ) (l := l) r.g r.m ((D.C:E3 → ℝ) 0) (ctAt L ε D.cov)
    have hct : -(2*scalingDimension ε) = -(3-ε)/2 := by unfold scalingDimension; ring
    have hf : jointNorm n (activityRadius c d) κ α f ≤ ENNReal.ofReal (C*d^(1/4:ℝ)) := by
      unfold f ctAt
      rw [hct]
      exact (H.pBound l r.g r.m δ hδ hδ' (hu z hz).couplings).1
    have h₁ := (Fluct.jet_size false n (activityRadius c d) κ α f Z φ).trans
      (mul_le_mul_of_nonneg_right hf zero_le)
    have h₂ := (value_le _ _ _).trans h₁
    have h₃ := joint_majorant hk α Z φ
    rw [← ENNReal.ofReal_mul (by positivity)] at h₂
    rw [mul_assoc]
    exact ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
      (Fluct.reg_pos ..).le)).mp h₂).trans (mul_le_mul_of_nonneg_left h₃ (by positivity))

end
end ConformalPhi4.BMS.Order.Line
