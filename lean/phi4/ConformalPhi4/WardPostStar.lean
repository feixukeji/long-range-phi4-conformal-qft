import ConformalPhi4.WardPostScale

/-! A uniform extraction error on the whole small ball in the
integrated zero-field norm. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.BMS.Joint
noncomputable section
open Flow Flow.FC Tiling Extraction Classical
set_option maxHeartbeats 1500000
variable {σ L : ℕ} {hσ : 2 ≤ σ} {ho : Odd L} {y : Blk} {X Z : Finset Blk}
  {K₁ K₀ Kv CL A κ κ' c γ G e gbar p cL es er η δ : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D} {u : StepInput σ hσ}
  {K w J : ∀ X, Activity σ hσ X}
variable (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
  (S : StepEstimates K₁ K₀ CL A κ κ' c cL es er σ L hσ ho e gbar p η D M)
  (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ') (hK₀ : 0 < K₀)
  (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/6) (hu : InStepRange L A A κ c e gbar δ η u)
  (hc : InCouplingRange A gbar (1/6) u.g u.m) (hCL : 0 < CL) (hes : 0 < es) (her : 0 < er)
  {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/2) (hv : 3*(CL*gbar^2) ≤ 2*d*Real.log 2)
  (hR : 3*er ≤ 2*d*(cL*(gbar^2)⁻¹))
open private StepLine.on_disk from ConformalPhi4.WardExtractRest

include H S hk ha hK₀ hδ hδ' hu hc hCL hes her hd hd' hv hR in
theorem post_star (hJ : SupportedOnPolymers L 1 (fun X => J X))
    (hsmall : globalZeroNorm L 1 (p+4) (referenceRadius L e) (fun X => J X) ≤ ENNReal.ofReal es) :
    globalZeroNorm L 1 p (referenceRadius L e)
      (post L e D.cov M.P u (fun X => J X) - fun X => (J X).toFun) ≤
    ENNReal.ofReal (4 * (K₀ * (es + CL/er)) * d) := by
  let f := scaledPost L e D.cov M.P u J
  have ht (l : Blk) : TraceBound σ hσ {l} := H.traceBound hk (i := l.lev) (by simp) ha
  have hj : JetLine L 1 d f := jetLine_of_entire
    (fun X hx => post_entire ho (fun l _ => ht l) hx J) _
  have he : f 1 - f 0 = post L e D.cov M.P u (fun X => J X) - fun X => (J X).toFun := by
    unfold f; rw [post_one,post_zero hJ]
  rw [← he]
  refine (hj.weighted p 0 0 (referenceRadius L e) ENNReal.one_ne_top).2.trans
    (probe_bound hd hd' (by positivity) ?_)
  intro τ hτ
  let G₀ := fun W l => τ * stepF₀ L e D.cov M.P u W l
  let G₁ := fun W l x => τ * stepF₁ L e D.cov M.P u W l x
  have hf (W l) : Regular (G₁ W l) :=
    (Regular.const τ).mul ((ht l).extract_regular D ho _ _ _)
  let F := fun W l => (hf W l).choose
  have hF : (fun W l φ => F W l φ) = G₁ := funext fun W => funext fun l => (hf W l).choose_spec
  obtain ⟨_,_,_,h₂⟩ := S.extractionStability δ u hδ hδ' hu
  have hm := (S.stepCoefficients δ u hδ hδ' hu).2.2.2
  have hx := S.extractionBound _ _ hc J G₀ F er hJ le_rfl
  rw [hF] at hx
  rw [ENNReal.ofReal_mul hK₀.le,ENNReal.ofReal_add hes.le (by positivity)]
  exact (hx.2 (h₂.scale hm (StepLine.on_disk hd (by positivity) hv hτ)
    (StepLine.on_disk hd her.le hR hτ)) hsmall).trans
      (mul_le_mul_of_nonneg_left (add_le_add hsmall le_rfl) zero_le)

end
end ConformalPhi4.BMS.Joint
