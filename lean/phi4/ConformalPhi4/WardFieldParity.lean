import ConformalPhi4.WardOperatorFamily
import ConformalPhi4.WardSourceParity

/-! Invariance of the canonical integrands under simultaneous sign change.
All trace identities are used only on the appropriate closed cube. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 650000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {y : Blk} {X Y Z : Finset Blk} {p : ℝ}

theorem trace_neg (φ : Field σ hσ X) (x : X) (a : {a // a ∈ mi 2})
    {z : E3} (hz : z ∈ cube x.val.pos) :
    fieldTrace (-φ) x a z = -fieldTrace φ x a z := by
  simpa using trace_scale (-1) φ x a hz

theorem potential_neg {Y : Set E3} (hy : MeasurableSet Y) (g m : ℂ) (c : ℝ)
    (φ : Field σ hσ X) : potential Y g m c (-φ) = potential Y g m c φ := by
  refine sum_congr rfl fun l _ => setIntegral_congr_fun (hy.inter (cb_meas l.val)) fun z hz => ?_
  dsimp only
  rw [trace_neg φ l _ (cb_sub_cube hz.2)]
  simp [wick2,wick4,(show Even (4:ℕ) from ⟨2,rfl⟩).neg_pow]

theorem singleWeight_neg (g m : ℂ) (c : ℝ) (l : Blk) (φ : Field σ hσ X) :
    singleWeight g m c l (-φ) = singleWeight g m c l φ := by
  simp only [singleWeight,map_neg,potential_neg MeasurableSet.univ]

theorem fieldValue_neg (φ : Field σ hσ X) (z : E3) :
    fieldValue (-φ) z = -fieldValue φ z := by
  rw [fieldValue,fieldValue,← sum_neg_distrib]
  refine sum_congr rfl fun l _ => ?_
  by_cases hz : z ∈ cb l.val
  · rw [Set.indicator_of_mem hz,Set.indicator_of_mem hz,trace_neg φ l _ (cb_sub_cube hz)]
  · simp [hz]

theorem localQ_neg (L i : ℕ) (g : ℂ) (C : E3 → ℝ) (w : WeightedKernels)
    (φ : Field σ hσ X) : localQ L i g C w (-φ) = localQ L i g C w φ := by
  have h₁ (u v a b : ℝ) : W11 (-u) (-v) a b = W11 u v a b := by unfold W11; ring
  have h₂ (u v a b : ℝ) : W22 (-u) (-v) a b = W22 u v a b := by unfold W22; ring
  have h₃ (u v a b : ℝ) : W33 (-u) (-v) a b = W33 u v a b := by unfold W33; ring
  simp only [localQ,fieldValue_neg,h₁,h₂,h₃]

theorem stepInputK_neg {u : StepInput σ hσ} (hs : SupportedOnPolymers L 0 u.R)
    (he : RemainderSymmetry L 0 u.R) (C : E3 → ℝ) (X) (φ : Field σ hσ X) :
    stepInputK L 0 C u X (-φ) = stepInputK L 0 C u X φ := by
  by_cases hx : IsPoly L 0 X
  · rw [stepInputK,stepInputK,localQ_neg,potential_neg MeasurableSet.univ,he.even _ hx]
  · rw [stepInputK_supported C hs _ hx,stepInputK_supported C hs _ hx]

theorem extractF₁_neg (ho : Odd L) (d : ℝ) (C : Cov) (g : ℂ) (W : Finset Blk)
    (a : Finset Blk → Fin 6 → ℂ) {l : Blk} (φ : Field σ hσ {l}) :
    extractF₁ L d C g W a (-φ) = extractF₁ L d C g W a φ := by
  have hv (r : E3) (hr : r ∈ cb l) : blockValue (-φ) r = -blockValue φ r :=
    trace_neg φ ⟨l,mem_singleton_self _⟩ _ (cb_sub_cube hr)
  have hp (r : E3) (hr : r ∈ cb l) (j : Fin 3) :
      blockPartial (-φ) j r = -blockPartial φ j r :=
    trace_neg φ ⟨l,mem_singleton_self _⟩ _ (cb_sub_cube hr)
  have hq : extractQ L d C g W (-φ) = extractQ L d C g W φ := by
    unfold extractQ
    refine congrArg (g^2 * ·) (setIntegral_congr_fun (cb_meas l) fun r hr => ?_)
    dsimp only
    rw [hv r hr]
    simp [(show Even (4:ℕ) from ⟨2,rfl⟩).neg_pow]
  have hr : localExtractR L d W a (-φ) = localExtractR L d W a φ := by
    refine sum_congr rfl fun Y _ => sum_congr rfl fun x hx =>
      setIntegral_congr_fun (cb_meas x) fun r hr => ?_
    have hm : (L:ℝ)⁻¹ • r ∈ cb l := by
      rw [← (mem_filter.mp hx).2]; exact shrink_cb ho x ⟨r,hr,rfl⟩
    simp only [extractionPolynomial,hv _ hm,hp _ hm,mul_neg,Complex.ofReal_neg,neg_sq,
      (show Even (4:ℕ) from ⟨2,rfl⟩).neg_pow,neg_mul,neg_neg]
  rw [extractF₁,extractF₁,hq,hr]

theorem extractBackground_neg (ho : Odd L) (e : ℝ) (C : Cov) (μ : Measure Sm)
    (u : StepInput σ hσ) {I J : ∀ X, Activity σ hσ X} (h : ∀ X φ, I X (-φ) = J X φ)
    (Z) (φ : Field σ hσ Z) :
    extractBackground L e C μ u I Z (-φ) = extractBackground L e C μ u J Z φ := by
  simp only [extractBackground,extractionFor,coarsePotential,stepF₁,map_neg,
    potential_neg MeasurableSet.univ,extractF₁_neg ho,h]

variable {K₁ e : ℝ} {D : CovarianceData K₁ σ L e} (M : FluctuationLaw D)

theorem FluctuationLaw.integral_flip (f : Sm → ℂ) :
    (∫ ζ, f ζ ∂M.P) = ∫ ζ, f (-ζ) ∂M.P := by
  have h := integral_map_equiv (μ := M.P) (MeasurableEquiv.neg Sm) f
  change (∫ ζ, f ζ ∂M.P.map (fun x => -x)) = _ at h
  rw [M.neg_invariant] at h
  exact h

theorem onFine_neg (g m : ℂ) (c ct : ℝ) {I J : ∀ X, Activity σ hσ X}
    (h : ∀ X φ, I X (-φ) = J X φ) (Z) (φ : Field σ hσ (kids L Z)) :
    onFine L M.P (fun _ => 1) g m c ct I Z (-φ) =
      onFine L M.P (fun _ => 1) g m c ct J Z φ := by
  have hh (X) (ψ : Field σ hσ (kids L Z)) : readSub I X (-ψ) = readSub J X ψ := by
    simp only [readSub,map_neg,h]
  unfold onFine Reblock.𝒮 Extraction.act
  refine sum_congr rfl fun 𝒜 _ => ?_
  unfold Reblock.wgt
  split_ifs
  · simp only [Pi.mul_apply,Finset.prod_apply,singleWeight_neg]
    rw [M.integral_flip]
    simp only [map_neg,← neg_add,hh,singleWeight_neg]
  · rfl


namespace StepLine

variable {M : FluctuationLaw D} {u : StepInput σ hσ} {ho : Odd L}
  {K K' w w' : ∀ X, Activity σ hσ X}
  (T : StepLine M ho u K w y) (T' : StepLine M ho u K' w' y)
  (hK : ∀ X φ, K X (-φ) = K' X φ) {s : ℂ} (hw : ∀ X φ, w X (-φ) = s * w' X φ)

include hK hw in
theorem output_flip (z : ℂ) (Z) (φ : Field σ hσ Z) :
    T.output z Z (-φ) = T'.output (z*s) Z φ := by
  apply extractBackground_neg ho e D.cov M.P u
  intro X ψ
  rw [congrFun (T.formula z) X,congrFun (T'.formula (z*s)) X]
  by_cases hx : IsPoly L 1 X
  · rw [fluctuationFor_onFine ho hx _ T.localP,fluctuationFor_onFine ho hx _ T'.localP,map_neg]
    refine onFine_neg M _ _ _ _ (fun Y x => ?_) _ _
    change K Y (-x) + z*w Y (-x) = K' Y x + (z*s)*w' Y x
    rw [hK,hw,mul_assoc]
  · simp [fluctuationFor,hx]

include hK hw in
theorem marked_flip (Z) (φ : Field σ hσ Z) :
    T.marked Z (-φ) = s * T'.marked Z φ := by
  change T.output 1 Z (-φ) - T.output 0 Z (-φ) = _
  rw [T.output_flip T' hK hw,T.output_flip T' hK hw,one_mul,zero_mul,T'.output_eq s]
  exact add_sub_cancel_left _ _

include hw in
theorem bare_flip (hy : ∀ X, y ∉ X → ∀ φ, w X φ = 0)
    (hy' : ∀ X, y ∉ X → ∀ φ, w' X φ = 0) (hz : IsPoly L 1 Z) (φ : Field σ hσ Z) :
    T.bare Z (-φ) = s * T'.bare Z φ := by
  rw [T.bare_formula hy hz,T'.bare_formula hy' hz,map_neg,principalSum,principalSum,mul_sum]
  refine sum_congr rfl fun X hX => ?_
  have hx := mem_powerset.mp (mem_filter.mp hX).1
  rw [M.integral_flip,← mul_assoc,← integral_const_mul]
  simp only [singleWeight_neg,map_neg,← neg_add,readSub,dif_pos hx,hw]

end StepLine

end
end ConformalPhi4.BMS
