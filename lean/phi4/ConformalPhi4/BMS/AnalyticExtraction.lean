import ConformalPhi4.BMS.AnalyticReadout
import ConformalPhi4.WardBlockPolynomial

/-! 抽取的全部参数依赖均为有限运算。细块积分中的场保持不变，
系数沿直线变化，故可直接使用有限维复线性积分映射。 -/

open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.BMS.Order.Line
open Flow Flow.FC Tiling Classical Polymer Extraction QEstimate
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {n σ L : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}
    {K₁ K Kᵥ C A κ κ' c G ε d p δ η : ℝ}
    {D : CovarianceData K₁ σ L ε} {M : FluctuationLaw D}
    {u v : StepInput σ hσ} {U : Set ℂ}

lemma extract_diff (L : ℕ) (Λ : Finset Blk) (b : ℂ → Blk → ℂ)
    (k : ℂ → Finset Blk → ℂ) (F : ℂ → Finset Blk → Blk → ℂ)
    (v : ℂ → Blk → ℂ) (Z : Finset Blk) {z : ℂ}
    (hb : ∀ i, DifferentiableAt ℂ (fun t => b t i) z)
    (hk : ∀ X, DifferentiableAt ℂ (fun t => k t X) z)
    (hf : ∀ X i, DifferentiableAt ℂ (fun t => F t X i) z)
    (hv : ∀ i, DifferentiableAt ℂ (fun t => v t i) z) :
    DifferentiableAt ℂ (fun t => extractStep L Λ (b t) (k t) (F t) (v t) Z) z := by
  let a := fun t W i => Complex.exp (F t W i)
  let S := SmA L Λ
  have ha (W i) : DifferentiableAt ℂ (fun t => a t W i) z := (hf W i).cexp
  have h₁ (i) : DifferentiableAt ℂ (fun t => newW (b t) (a t) S i) z :=
    (hb i).mul (DifferentiableAt.fun_finsetProd fun _ _ => ha _ i)
  have h₂ (X) : DifferentiableAt ℂ (fun t => Kt (Tch L) (b t) (k t) (a t) S X) z := by
    unfold Kt Jp Extraction.act Extraction.wt
    refine (hk X).sub ((DifferentiableAt.fun_finsetProd fun i _ => hb i).mul ?_)
    refine DifferentiableAt.fun_sum fun _ _ => DifferentiableAt.fun_finsetProd fun W _ => ?_
    exact (DifferentiableAt.fun_finsetProd fun i _ => ha W i).sub_const _
  unfold extractStep
  refine ((DifferentiableAt.fun_finsetProd fun i _ => (hv i).cexp).inv
    (prod_ne_zero_iff.mpr fun _ _ => Complex.exp_ne_zero _)).mul ?_
  unfold extr Extraction.act
  refine DifferentiableAt.fun_sum fun Y _ => ?_
  unfold Extraction.term
  by_cases h : Valid (Tch L) Y
  · simp only [if_pos h]
    refine ((DifferentiableAt.fun_finsetProd fun i _ => h₁ i).mul
      (DifferentiableAt.fun_finsetProd fun X _ => h₂ X)).mul
        (DifferentiableAt.fun_finsetProd fun W _ => ?_)
    exact (DifferentiableAt.fun_finsetProd fun i _ => (hf W i).neg.cexp).sub_const _
  · simp only [if_neg h]
    exact differentiableAt_const _

variable (hn : 9 ≤ n) (ho : Odd L) (hc : 0 < c) (hd : 0 < d)
    (H : LocalEstimates n K₁ K Kᵥ C A κ κ' c (1/8) G σ L hσ ε d p D M)
    (hU : IsOpen U) (hu : ∀ z ∈ U, InStepRange n L A A κ c ε d δ η (affineInput u v z))
include hn ho hc hd H hU hu

lemma vacuum_diff (W : Finset Blk) (l : Blk) {z : ℂ} (hz : z ∈ U) :
    DifferentiableAt ℂ (fun t => stepF₀ L ε D.cov M.P (affineInput u v t) W l) z := by
  unfold stepF₀ extractF₀
  refine DifferentiableAt.add ?_ (DifferentiableAt.fun_sum fun Y hY =>
    DifferentiableAt.fun_sum fun _ _ => ?_)
  · simp only [affineInput]; fun_prop
  have ht (j) := (coeff hn ho.pos hc hd H hU hu (mem_filter.mp hY).2.1 j).differentiableAt
    (hU.mem_nhds hz)
  unfold wickConstant
  exact ((ht 5).add ((ht 1).const_mul _)).add ((ht 0).const_mul _)

lemma counter_diff (W : Finset Blk) {l : Blk} (φ : Field σ hσ {l}) {z : ℂ} (hz : z ∈ U) :
    DifferentiableAt ℂ (fun t => stepF₁ L ε D.cov M.P (affineInput u v t) W l φ) z := by
  unfold stepF₁ extractF₁
  refine DifferentiableAt.sub (DifferentiableAt.add ?_ ?_)
    (vacuum_diff hn ho hc hd H hU hu W l hz)
  · simp only [extractQ,affineInput]; fun_prop
  unfold localExtractR
  refine DifferentiableAt.fun_sum fun Y hY => DifferentiableAt.fun_sum fun i hi => ?_
  have h : DifferentiableAt ℂ (fun t => stepRCoef L ε D.cov M.P (affineInput u v t) Y) z :=
    differentiableAt_pi.mpr fun j =>
      (coeff hn ho.pos hc hd H hU hu (mem_filter.mp hY).2.1 j).differentiableAt (hU.mem_nhds hz)
  exact (Volume.polyIntegral ho (scalingDimension ε) φ (mem_filter.mp hi).2).toContinuousLinearMap.differentiableAt.comp z h

lemma subtract_diff (hs : 4 ≤ σ) (w : WeightedKernels) (hx : IsPoly L 1 X)
    (φ : Field σ hσ X) {z : ℂ} (hz : z ∈ U) :
    let out := fun y => concreteStep L ho (scalingDimension ε) D.cov M.P id w (affineInput u v y)
    DifferentiableAt ℂ (fun y => localQ L 1 (out y).g D.Cp (out y).w φ *
      Complex.exp (-potential Set.univ (out y).g (out y).m ((D.Cp : E3 → ℝ) 0) φ)) z := by
  intro out
  obtain ⟨hg,hm⟩ := couplings hn ho.pos hc hd H hU hu ho w
  have hg' : DifferentiableAt ℂ (fun y => (out y).g) z := (hg z hz).differentiableAt
  have hm' : DifferentiableAt ℂ (fun y => (out y).m) z := (hm z hz).differentiableAt
  refine DifferentiableAt.mul ?_ (potential_parameter _ _ _ φ hg' hm').neg.cexp
  let d' := scalingDimension ε
  have hL : 1 ≤ (L:ℝ) := by exact_mod_cast ho.pos
  have hw (y : ℂ) : (out y).w = (w + u.w.dilate L d' hL) + y • v.w.dilate L d' hL := by
    change w + (u.w + y • v.w).dilate L d' hL = _
    rw [dilate_affine]
    exact weighted_ext (funext fun i => (add_assoc (w.data i) _ _).symm)
  have hcp : CovBound K₁ D.Cp := fun a ha y hy => (D.shortDistance a ha y hy).2
  have hr : EvenCov D.Cp := D.reflection_Cp
  simp_rw [hw,q_affine hs ho.pos hx hcp hr]
  exact (hg'.pow 2).mul (by fun_prop)

end
end ConformalPhi4.BMS.Order.Line
