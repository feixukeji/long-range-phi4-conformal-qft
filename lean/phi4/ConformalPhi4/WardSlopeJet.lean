import ConformalPhi4.WardBareDerivative
import ConformalPhi4.WardWickDom

/-! Joint measurability of all jets of the second factor V′
as its evaluation point ranges over a block. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal ContDiff
namespace ConformalPhi4.BMS.Wick
noncomputable section
open Flow Flow.FC Tiling Classical Projection Spatial
set_option maxHeartbeats 1400000
variable {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} (x : X)
  (B : TraceBound σ hσ X) {h : ℝ} {z : E3} {g m c : ℝ}
local notation "VX" => Field σ hσ X

lemma parameter_jet {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : W × E → ℂ} (hf : ContDiff ℝ 9 F) (j : ℕ) (hj : j ≤ 9) (x : E) :
    Continuous (fun z => iteratedFDeriv ℝ j (fun y => F (z,y)) x) := by
  let i := ContinuousLinearMap.inr ℝ W E
  let a := ContinuousMultilinearMap.compContinuousLinearMapL (F := ℂ) (fun _ : Fin j => i)
  have he (z : W) : iteratedFDeriv ℝ j (fun y => F (z,y)) x = a (iteratedFDeriv ℝ j F (z,x)) := by
    let f := fun t : W × E => F ((z,0)+t)
    have h : ContDiff ℝ 9 f := hf.comp (contDiff_const.add contDiff_id)
    have h' : (fun y => F (z,y)) = f ∘ i := by funext y; simp [f,i]
    rw [h',i.iteratedFDeriv_comp_right h x (by exact_mod_cast hj)]
    unfold f
    rw [iteratedFDeriv_comp_add_left,show (z,(0:E))+i x = (z,x) by simp [i]]
    rfl
  simp_rw [he]
  exact a.continuous.comp (((contDiff_nat_iff_continuous_differentiable.mp hf).1 j hj).comp
    (continuous_id.prodMk continuous_const))

def evalOn (B : TraceBound σ hσ X) (z : cube x.val.pos) : VX →L[ℝ] ℝ :=
  evaluation x z.property B (zeroIndex 2)

lemma continuous_evalOn : Continuous (evalOn x B) := by
  have hp := B.choose_spec.1
  suffices LipschitzWith ⟨3 * B.choose,by positivity⟩ (evalOn x B) from this.continuous
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro y z
  rw [dist_eq_norm,Subtype.dist_eq,dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (show 0 ≤ 3 * B.choose * ‖y.val-z.val‖ by positivity) fun φ => ?_
  change |fieldTrace φ x (zeroIndex 2) y.val - fieldTrace φ x (zeroIndex 2) z.val| ≤
    3 * B.choose * ‖y.val-z.val‖ * ‖φ‖
  exact (value_lip φ x y.property z.property).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (B.choose_spec.2 φ) (by norm_num : (0:ℝ) ≤ 3))
    (norm_nonneg _)).trans_eq (by ring))

def kernelSlope (x : X) (w : E3 → ℝ) (g m c : ℝ) (z : E3) (φ : VX) : ℂ :=
  if z ∈ cube x.val.pos then (w z : ℂ) * slope x z g m c φ else 0

private lemma measurable_block {E : Type} [NormedAddCommGroup E] {l : Blk} {f : E3 → E}
    (h : ContinuousOn f (cube l.pos)) : AEStronglyMeasurable f (volume.restrict (cb l)) :=
  (h.mono (fun _ hz => cb_sub_cube hz)).aestronglyMeasurable (cb_meas l)

include B in
lemma kernelSlope_meas {w : E3 → ℝ} (hw : Continuous w) (j : ℕ) (hj : j ≤ 9)
    (φ : VX) :
    AEStronglyMeasurable
      (fun z => iteratedFDeriv ℝ j (kernelSlope x w g m c z) φ) (volume.restrict (cb x.val)) := by
  let F : (ℝ × (VX →L[ℝ] ℝ)) × VX → ℂ :=
    fun p => (p.1.1:ℂ) * (Ward1.v1 g m c (p.1.2 p.2) : ℂ)
  have hF : ContDiff ℝ 9 F := by
    apply ContDiff.mul
    · exact Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_fst)
    · have h : ContDiff ℝ 9 (Ward1.v1 g m c) := by unfold Ward1.v1; fun_prop
      exact Complex.ofRealCLM.contDiff.comp (h.comp ((contDiff_snd.comp contDiff_fst).clm_apply contDiff_snd))
  have ht : Continuous (fun z : cube x.val.pos => (w z.val,evalOn x B z)) :=
    (hw.comp continuous_subtype_val).prodMk (continuous_evalOn x B)
  have hc := (parameter_jet hF j hj φ).comp ht
  have hc' : ContinuousOn (fun z => iteratedFDeriv ℝ j (kernelSlope x w g m c z) φ)
      (cube x.val.pos) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine hc.congr fun z => ?_
    have he : kernelSlope (hσ := hσ) x w g m c z.val = fun ψ => F ((w z.val,evalOn x B z),ψ) := by
      funext ψ; rw [kernelSlope,if_pos z.property]; rfl
    simp only [Set.domRestrict_apply,he,Function.comp_apply]
  exact measurable_block (E := VX [×j]→L[ℝ] ℂ) (l := x.val) hc'

end
end ConformalPhi4.BMS.Wick
