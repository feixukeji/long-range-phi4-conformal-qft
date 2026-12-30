import ConformalPhi4.WardSpace

/-! Linearity in the mark, allowing independent choices of the B9 representatives. -/
open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.StepLine
noncomputable section
open Flow Flow.FC Tiling Ins Classical

variable {σ L : ℕ} {hσ : 2 ≤ σ} {hL : Odd L} {y : Blk}
  {K₁ K₀ Kv CL A κ κ' c γ G e gbar p : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D} {u : StepInput σ hσ}
  {K w K₁' w₁ K₂ w₂ : ∀ X, Activity σ hσ X}
  (T : StepLine M hL u K w y) (T₁ : StepLine M hL u K₁' w₁ y) (T₂ : StepLine M hL u K₂ w₂ y)
  (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
  (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ') (hg : 0 < gbar)
  (hc : InCouplingRange A gbar (1/6) u.g u.m) (hh : 0 < activityRadius c gbar)

include H hk ha hg hc hh

theorem combine {a b z z₁ z₂ : ℂ} (hab : a+b = 1)
    (hl : LineAt y a b (perturb K w z) (perturb K₁' w₁ z₁) (perturb K₂ w₂ z₂))
    (hu : ∀ X, fieldNorm (activityRadius c gbar) κ (perturb K₁' w₁ z₁ X) ≠ ⊤)
    (hv : ∀ X, fieldNorm (activityRadius c gbar) κ (perturb K₂ w₂ z₂ X) ≠ ⊤)
    (Z) (hz : up (L := L) y ∈ Z) (φ : Field σ hσ Z) :
    T.output z Z φ = a*T₁.output z₁ Z φ + b*T₂.output z₂ Z φ := by
  have hJ : LineAt (up (L := L) y) a b (T.J z) (T₁.J z₁) (T₂.J z₂) := by
    intro X x
    have e₀ : T.J z X x = _ := congrFun (congrFun (T.formula z) X) x
    have e₁ : T₁.J z₁ X x = _ := congrFun (congrFun (T₁.formula z₁) X) x
    have e₂ : T₂.J z₂ X x = _ := congrFun (congrFun (T₂.formula z₂) X) x
    rw [e₀,e₁,e₂]
    by_cases hx : IsPoly L 1 X
    · rw [fluctuationFor_onFine hL hx _ T.localP,fluctuationFor_onFine hL hx _ T₁.localP,
        fluctuationFor_onFine hL hx _ T₂.localP]
      exact H.affine_fine hL hx hk ha hg hc hh hl hab hu hv measurable_const
        (by simp only [abs_one,one_mul]; exact H.largeReg_double hk (kids_level hL (i := 0) hx.2) ha) _ _
    · simp only [fluctuationFor,if_neg hx]; exact Comb.zero
  exact (hJ.extraction hab hL.pos e D.cov M.P u Z φ).1 hz

set_option maxHeartbeats 800000 in
theorem marked_linear
    (hK₁ : ∀ X φ, K₁' X φ = K X φ) (hK₂ : ∀ X φ, K₂ X φ = K X φ)
    (hu : ∀ X, fieldNorm (activityRadius c gbar) κ (K X) ≠ ⊤)
    (hf : ∀ X, fieldNorm (activityRadius c gbar) κ (w₁ X) ≠ ⊤)
    (hv : ∀ X, fieldNorm (activityRadius c gbar) κ (w₂ X) ≠ ⊤)
    (hy₁ : ∀ X, y ∉ X → ∀ φ, w₁ X φ = 0) (hy₂ : ∀ X, y ∉ X → ∀ φ, w₂ X φ = 0)
    {a b : ℂ} (he : ∀ X φ, w X φ = a*w₁ X φ + b*w₂ X φ) (Z) (φ : Field σ hσ Z) :
    T.marked Z φ = a*T₁.marked Z φ + b*T₂.marked Z φ := by
  by_cases hz : up (L := L) y ∈ Z
  swap
  · rw [T.off Z hz,T₁.off Z hz,T₂.off Z hz]; ring
  have hl (z : ℂ) : LineAt y (1/2) (1/2) (perturb K w z)
      (perturb K₁' w₁ (2*a*z)) (perturb K₂ w₂ (2*b*z)) := by
    intro X x
    change Comb _ _ _ (K X x + z*w X x) (K₁' X x + (2*a*z)*w₁ X x) (K₂ X x + (2*b*z)*w₂ X x)
    rw [he,hK₁,hK₂]
    exact ⟨fun _ => by ring,fun h => by simp [hy₁ _ h,hy₂ _ h]⟩
  have hfin (z : ℂ) (Q v : ∀ X, Activity σ hσ X) (hq : ∀ X φ, Q X φ = K X φ)
      (hw : ∀ X, fieldNorm (activityRadius c gbar) κ (v X) ≠ ⊤) (X) :
      fieldNorm (activityRadius c gbar) κ (perturb Q v z X) ≠ ⊤ := by
    have hq' : (Q X).toFun = (K X).toFun := funext (hq X)
    have hq'' : fieldNorm (activityRadius c gbar) κ (Q X) ≠ ⊤ := hq'.symm ▸ hu X
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hq'',ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top (hw X)⟩) ((fieldNorm_add_le _ _ (Q X) ((v X).smul z)).trans
        (add_le_add le_rfl (fieldNorm_smul_le _ _ _ _)))
  have h (z) := T.combine T₁ T₂ H hk ha hg hc hh (by norm_num : (1/2:ℂ)+1/2=1)
    (hl z) (hfin _ _ _ hK₁ hf) (hfin _ _ _ hK₂ hv) Z hz φ
  have h₁ := h 1
  have h₀ := h 0
  rw [T.output_eq 1, T₁.output_eq, T₂.output_eq] at h₁
  simp only [mul_zero] at h₀
  rw [h₀] at h₁
  linear_combination h₁

omit hg hc in
private lemma average (v : ∀ X, Activity σ hσ X)
    (hfin : ∀ X, fieldNorm (activityRadius c gbar) κ (v X) ≠ ⊤)
    {Y X : Finset Blk} (hy : ∀ l ∈ Y, l.lev = 0) (hx : X ⊆ Y) :
    RegularIntegral M.P (fun (x : Field σ hσ Y) ζ =>
      readSub v X (restrictSmooth σ hσ Y ζ + x)) := by
  have hz : ∀ l ∈ X, l.lev = 0 := fun l hl => hy _ (hx hl)
  have hi := H.largeReg_double hk hz ha
  have hd := (v X).weightedShift_dom hk hh ENNReal.toReal_nonneg
    (ENNReal.ofReal_toReal (hfin X)).symm.le (μ := M.P) (r := fun _ => 1) measurable_const
      (by simp only [abs_one,one_mul]; exact hi)
  have hu (φ : Field σ hσ X) := hd.integrable φ
  simp only [Activity.weightedShift,Activity.smul,one_smul,Activity.shift] at hu
  obtain ⟨J,hJ⟩ := H.average_regular hk hz ha (v X) hh ENNReal.toReal_nonneg
    (ENNReal.ofReal_toReal (hfin X)).symm.le
  simp only [readSub,dif_pos hx,map_add,restrictField_restrictSmooth]
  exact ⟨fun x => hu _, (show Regular _ from ⟨J,hJ⟩).restrict hx⟩

omit hg hc in
theorem bare_regular (hd : 0 ≤ scalingDimension e)
    (hf : ∀ X, fieldNorm (activityRadius c gbar) κ (w X) ≠ ⊤)
    (hy : ∀ X, y ∉ X → ∀ φ, w X φ = 0) (Z) (hz : IsPoly L 1 Z) : Regular (T.bare Z) := by
  rw [funext (T.bare_formula hy hz)]
  refine Regular.shrink hL _ _ ?_ hd
  unfold principalSum
  have hY := kids_level hL (i := 0) hz.2
  refine Regular.sum _ fun X hX => Regular.mul
    (average H hk ha hh w hf hY (mem_powerset.mp (mem_filter.mp hX).1)).2
    (Regular.prod _ fun l hl => ?_)
  have hm := (mem_sdiff.mp hl).1
  exact singleWeight_regular _ _ _ hm
    (H.traceBound hk (i := 0) (by simpa using hY l hm) ha)

omit hg hc in
theorem bare_linear
    (hf : ∀ X, fieldNorm (activityRadius c gbar) κ (w₁ X) ≠ ⊤)
    (hv : ∀ X, fieldNorm (activityRadius c gbar) κ (w₂ X) ≠ ⊤)
    (hy : ∀ X, y ∉ X → ∀ φ, w X φ = 0)
    (hy₁ : ∀ X, y ∉ X → ∀ φ, w₁ X φ = 0) (hy₂ : ∀ X, y ∉ X → ∀ φ, w₂ X φ = 0)
    {a b : ℂ} (he : ∀ X φ, w X φ = a*w₁ X φ + b*w₂ X φ)
    (Z) (hz : IsPoly L 1 Z) (φ : Field σ hσ Z) :
    T.bare Z φ = a*T₁.bare Z φ + b*T₂.bare Z φ := by
  rw [T.bare_formula hy hz,T₁.bare_formula hy₁ hz,T₂.bare_formula hy₂ hz]
  unfold principalSum
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun X hX => ?_
  have hx := mem_powerset.mp (mem_filter.mp hX).1
  have hY := kids_level hL (i := 0) hz.2
  have h₁ := (average H hk ha hh w₁ hf hY hx).1
  have h₂ := (average H hk ha hh w₂ hv hY hx).1
  have hr (ψ : Field σ hσ (kids L Z)) : readSub w X ψ =
      a * readSub w₁ X ψ + b * readSub w₂ X ψ := by simp only [readSub,dif_pos hx,he]
  simp_rw [hr]
  rw [integral_add ((h₁ _).const_mul a) ((h₂ _).const_mul b),integral_const_mul,integral_const_mul]
  ring

end
end ConformalPhi4.BMS.StepLine
