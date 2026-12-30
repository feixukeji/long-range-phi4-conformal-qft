import ConformalPhi4.Limit.Linear

/-! 在本副本中复核 WardFieldParity、WardParity 的变号公式，
用于居中常数投影。这里只用到无源步骤的变号等式。 -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Tiling BMS Classical
set_option maxHeartbeats 650000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {y : Blk} {X Y Z : Finset Blk} {p : ℝ}
section
theorem trace_neg (φ : BMS.Field σ hσ X) (x : X) (a : {a // a ∈ mi 2})
    {z : E3} (hz : z ∈ cube x.val.pos) :
    fieldTrace (-φ) x a z = -fieldTrace φ x a z := by
  simpa using trace_scale (-1) φ x a hz

theorem potential_neg {Y : Set E3} (hy : MeasurableSet Y) (g m : ℂ) (c : ℝ)
    (φ : BMS.Field σ hσ X) : potential Y g m c (-φ) = potential Y g m c φ := by
  refine sum_congr rfl fun l _ => setIntegral_congr_fun (hy.inter (cb_meas l.val)) fun z hz => ?_
  dsimp only
  rw [trace_neg φ l _ (cb_sub_cube hz.2)]
  simp [wick2,wick4,(show Even (4:ℕ) from ⟨2,rfl⟩).neg_pow]

theorem singleWeight_neg (g m : ℂ) (c : ℝ) (l : Blk) (φ : BMS.Field σ hσ X) :
    singleWeight g m c l (-φ) = singleWeight g m c l φ := by
  simp only [singleWeight,map_neg,potential_neg MeasurableSet.univ]

theorem fieldValue_neg (φ : BMS.Field σ hσ X) (z : E3) :
    fieldValue (-φ) z = -fieldValue φ z := by
  rw [fieldValue,fieldValue,← sum_neg_distrib]
  refine sum_congr rfl fun l _ => ?_
  by_cases hz : z ∈ cb l.val
  · rw [Set.indicator_of_mem hz,Set.indicator_of_mem hz,trace_neg φ l _ (cb_sub_cube hz)]
  · simp [hz]

theorem localQ_neg (L i : ℕ) (g : ℂ) (C : E3 → ℝ) (w : WeightedKernels)
    (φ : BMS.Field σ hσ X) : localQ L i g C w (-φ) = localQ L i g C w φ := by
  have h₁ (u v a b : ℝ) : W11 (-u) (-v) a b = W11 u v a b := by unfold W11; ring
  have h₂ (u v a b : ℝ) : W22 (-u) (-v) a b = W22 u v a b := by unfold W22; ring
  have h₃ (u v a b : ℝ) : W33 (-u) (-v) a b = W33 u v a b := by unfold W33; ring
  simp only [localQ,fieldValue_neg,h₁,h₂,h₃]

theorem stepInputK_neg {u : StepInput σ hσ} (hs : SupportedOnPolymers L 0 u.R)
    (he : RemainderSymmetry L 0 u.R) (C : E3 → ℝ) (X) (φ : BMS.Field σ hσ X) :
    stepInputK L 0 C u X (-φ) = stepInputK L 0 C u X φ := by
  by_cases hx : IsPoly L 0 X
  · rw [stepInputK,stepInputK,localQ_neg,potential_neg MeasurableSet.univ,he.even _ hx]
  · rw [stepInputK_supported C hs _ hx,stepInputK_supported C hs _ hx]

theorem extractF₁_neg (ho : Odd L) (d : ℝ) (C : Cov) (g : ℂ) (W : Finset Blk)
    (a : Finset Blk → Fin 6 → ℂ) {l : Blk} (φ : BMS.Field σ hσ {l}) :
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
    (Z) (φ : BMS.Field σ hσ Z) :
    extractBackground L e C μ u I Z (-φ) = extractBackground L e C μ u J Z φ := by
  simp only [extractBackground,extractionFor,coarsePotential,stepF₁,map_neg,
    potential_neg MeasurableSet.univ,extractF₁_neg ho,h]

variable {K₁ e : ℝ} {D : CovarianceData K₁ σ L e} (M : FluctuationLaw D)

theorem integral_flip (f : Sm → ℂ) :
    (∫ ζ, f ζ ∂M.P) = ∫ ζ, f (-ζ) ∂M.P := by
  have h := integral_map_equiv (μ := M.P) (MeasurableEquiv.neg Sm) f
  change (∫ ζ, f ζ ∂M.P.map (fun x => -x)) = _ at h
  rw [M.neg_invariant] at h
  exact h

theorem onFine_neg (g m : ℂ) (c ct : ℝ) {I J : ∀ X, Activity σ hσ X}
    (h : ∀ X φ, I X (-φ) = J X φ) (Z) (φ : BMS.Field σ hσ (kids L Z)) :
    onFine L M.P (fun _ => 1) g m c ct I Z (-φ) =
      onFine L M.P (fun _ => 1) g m c ct J Z φ := by
  have hh (X) (ψ : BMS.Field σ hσ (kids L Z)) : readSub I X (-ψ) = readSub J X ψ := by
    simp only [readSub,map_neg,h]
  unfold onFine Reblock.𝒮 Extraction.act
  refine sum_congr rfl fun 𝒜 _ => ?_
  unfold Reblock.wgt
  split_ifs
  · simp only [Pi.mul_apply,Finset.prod_apply,singleWeight_neg]
    rw [integral_flip M]
    simp only [map_neg,← neg_add,hh,singleWeight_neg]
  · rfl


section

variable {M : FluctuationLaw D} {u : StepInput σ hσ} {ho : Odd L}
  {K K' w w' : ∀ X, Activity σ hσ X}
  (T : StepLine M ho u K w y) (T' : StepLine M ho u K' w' y)
  (hK : ∀ X φ, K X (-φ) = K' X φ) {s : ℂ} (hw : ∀ X φ, w X (-φ) = s * w' X φ)

include hK hw in
theorem output_flip (z : ℂ) (Z) (φ : BMS.Field σ hσ Z) :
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
theorem marked_flip (Z) (φ : BMS.Field σ hσ Z) :
    T.marked Z (-φ) = s * T'.marked Z φ := by
  change T.output 1 Z (-φ) - T.output 0 Z (-φ) = _
  rw [output_flip T T' hK hw,output_flip T T' hK hw,one_mul,zero_mul,T'.output_eq s]
  exact add_sub_cancel_left _ _


end
end
variable {h t κ : ℝ}

lemma fieldJet_neg_le {f : BMS.Field σ hσ X → ℂ} (hf : Regular f) (r : ℝ) (φ : BMS.Field σ hσ X) :
    fieldJet r (fun ψ => f (-ψ)) φ ≤ fieldJet r f (-φ) := by
  obtain ⟨K,rfl⟩ := hf
  let S := -(ContinuousLinearMap.id ℝ (BMS.Field σ hσ X))
  unfold fieldJet activityJet
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ zero_le
  change sharp _ (iteratedFDeriv ℝ i (K.toFun ∘ S) φ) ≤ _
  have hi' : i ≤ 9 := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [S.iteratedFDeriv_comp_right K.smooth φ (by exact_mod_cast hi')]
  refine iSup_le fun u => ?_
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  exact sharp_eval_le _ _ fun j => by simpa [S] using (u j).property

lemma largeReg_neg (κ : ℝ) (φ : BMS.Field σ hσ X) : largeReg κ (-φ) = largeReg κ φ := by
  simp [largeReg,gradientEnergy]

open Anchored

def flipData (f : RemainderData σ hσ) : RemainderData σ hσ := fun X φ => f X (-φ)

lemma flip_field {f : RemainderData σ hσ} (hf : Anchored L h t κ y f) :
    globalFieldNorm L 0 0 h κ (flipData f) ≤ globalFieldNorm L 0 0 h κ f := by
  refine polymerNorm_mono_poly fun X _ => iSup_le fun φ => ?_
  have h₁ := fieldJet_neg_le (hf.regular X) h φ
  refine (ENNReal.div_le_div_right h₁ _).trans ?_
  exact le_iSup_of_le (-φ) (by rw [largeReg_neg])

lemma flip_star {f : RemainderData σ hσ} (hf : Anchored L h t κ y f) :
    globalZeroNorm L 0 0 t (flipData f) ≤ globalZeroNorm L 0 0 t f :=
  polymerNorm_mono_poly fun X _ => (fieldJet_neg_le (hf.regular X) t 0).trans_eq (by
    rw [neg_zero]; rfl)

lemma flip_ok {f : RemainderData σ hσ} (hf : Anchored L h t κ y f) :
    Anchored L h t κ y (flipData f) := by
  refine ⟨fun X hx φ => hf.support X hx (-φ),fun X hx φ => hf.anchor X hx (-φ),
    fun X => ?_,ne_top_of_le_ne_top hf.field (flip_field hf),
    ne_top_of_le_ne_top hf.star (flip_star hf)⟩
  exact (hf.regular X).pull (-(ContinuousLinearMap.id ℝ (BMS.Field σ hσ X)))
    (fun φ hφ => by simpa using hφ)

local notation "V" => (anchoredSpace σ hσ L h t κ y)

def flip : V →ₗ[ℝ] V where
  toFun v := ⟨_,flip_ok (spec v)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem flip_val (v : V) (X) (φ) : (flip v).val X φ = v.val X (-φ) := rfl

@[simp] theorem flip_flip (v : V) : flip (flip v) = v := by
  apply Subtype.ext
  funext X φ
  simp

theorem flip_size_le (v : V) : size (flip v) ≤ size v := by
  apply (ENNReal.ofReal_le_ofReal_iff (apply_nonneg size v)).mp
  rw [size_eq,size_eq]; exact flip_field (spec v)

theorem flip_star_le (v : V) : starNorm (flip v) ≤ starNorm v := by
  apply (ENNReal.ofReal_le_ofReal_iff (apply_nonneg starNorm v)).mp
  rw [star_eq,star_eq]; exact flip_star (spec v)

def even : V →ₗ[ℝ] V := (1/2:ℝ) • (LinearMap.id + flip)

theorem even_apply (v : V) : even v = (1/2:ℝ) • (v + flip v) := rfl

private lemma avg_eq {E : Type} [AddCommGroup E] [Module ℝ E] (v w : E) :
    (1/2:ℝ) • (v+w) = v ↔ w = v := by
  constructor
  · intro he
    have h' := congrArg (fun x : E => (2:ℝ) • x) he
    rw [smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul,two_smul] at h'
    exact add_left_cancel h'
  · intro he
    rw [he,← two_smul ℝ,smul_smul,show (1/2:ℝ)*2 = 1 by norm_num,one_smul]

theorem even_iff (v : V) : even v = v ↔ flip v = v := avg_eq v (flip v)

@[simp] theorem even_even (v : V) : even (even v) = even v := by
  apply (even_iff _).mpr
  apply Subtype.ext
  funext X x
  change (1/2:ℝ) • (v.val X (-x) + v.val X (- -x)) = (1/2:ℝ) • (v.val X x + v.val X (-x))
  rw [neg_neg,add_comm]

theorem flip_relabel {i : ℕ} {f g : RemainderData σ hσ}
    (he : ∀ X, IsPoly L i X → ∀ φ, f X (-φ) = g X φ) (hl : 1 ≤ L) :
    flipData (relabelRemainder L 0 i f) = relabelRemainder L 0 i g := by
  funext X φ
  simp only [flipData,relabelRemainder]
  split_ifs with hx
  · rw [map_neg,he _ (isPoly_blockAtLayer hl hx)]
  · rfl


end
end ConformalPhi4.Limit
