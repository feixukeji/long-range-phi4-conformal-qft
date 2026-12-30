import ConformalPhi4.WardCoverBound
import ConformalPhi4.WardUncovered
import ConformalPhi4.WardPrincipalAverage

/-! Lemma 3.1. The principal map, including an independent input regulator. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 650000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {y : Blk} {X Y Z : Finset Blk} {p : ℝ}

theorem localCost_sum {ι : Type*} {F : ι → Field σ hσ Z → ℂ} (s : Finset ι)
    (hF : ∀ i ∈ s, Regular (F i)) (r : ℝ) (k : Option ℝ) :
    localCost r k (fun φ => ∑ i ∈ s, F i φ) ≤ ∑ i ∈ s, localCost r k (F i) := by
  induction s using Finset.induction_on with
  | empty => cases k <;> simp [localCost,fieldNorm,zeroFieldNorm]
  | @insert i s hi ih =>
    have hs := fun j hj => hF j (mem_insert_of_mem hj)
    simp only [sum_insert hi]
    refine le_trans ?_ (add_le_add le_rfl (ih hs))
    obtain ⟨U,hu⟩ := hF i (mem_insert_self ..)
    obtain ⟨V,hv⟩ := Regular.sum s hs
    rw [← hu]
    have he (φ) : (∑ j ∈ s, F j φ) = V φ := congrFun hv.symm φ
    simp_rw [he]
    cases k with
    | none => exact fieldJet_add_le U V r 0
    | some a => exact fieldNorm_add_le r a U V

theorem cover_cost (ho : Odd L) (hl : (4096:ℝ)^9 ≤ L) (hp : p ≤ 10)
    (y : Blk) (r : ℝ) (k : Option ℝ)
    (F : ∀ Z, Finset Blk → Field σ hσ Z → ℂ)
    (a : Finset Blk → ℝ≥0∞)
    (hf : ∀ Z, IsPoly L 1 Z → ∀ X ∈ legalFibre L y Z, Regular (F Z X) ∧
      localCost r k (F Z X) ≤ (2^X.card * 2^Z.card) * a X) :
    globalCost L 1 p r k (fun Z φ => ∑ X ∈ legalFibre L y Z, F Z X φ) ≤
      ENNReal.ofReal ((4096:ℝ)^8) * polymerNorm L 0 0 a := by
  apply cover_sum (y := y)
  intro Z hz
  refine (mul_le_mul_of_nonneg_left
    (localCost_sum _ (fun X hx => (hf Z hz X hx).1) r k) zero_le).trans ?_
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun X hx => ?_
  refine (mul_le_mul_of_nonneg_left (hf Z hz X hx).2 zero_le).trans ?_
  rw [← mul_assoc,← mul_assoc _ (polymerWeight L 0 X)]
  obtain ⟨hm,hX⟩ := mem_filter.mp hx
  exact mul_le_mul_of_nonneg_right (cover_weight ho hl hp hX (mem_filter.mp hm).2.2) zero_le

def principalTerm (ho : Odd L) (e : ℝ) (D : Cov) (μ : Measure Sm) (g m : ℂ)
    (w : ∀ X, Activity σ hσ X) (Z X : Finset Blk) (φ : Field σ hσ Z) : ℂ :=
  if hu : ∀ x ∈ X, up (L := L) x ∈ Z then
    meanMark μ (w X) (shrinkField ho (scalingDimension e) hu φ) * uncovered L e D g m X φ
  else 0

def principalMap (ho : Odd L) (e : ℝ) (D : Cov) (μ : Measure Sm) (g m : ℂ) (y : Blk)
    (w : ∀ X, Activity σ hσ X) (Z : Finset Blk) (φ : Field σ hσ Z) : ℂ :=
  ∑ X ∈ legalFibre L y Z, principalTerm ho e D μ g m w Z X φ

variable {K₁ K₀ Kv CL A κ κ' c γ G e gbar : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D}
  (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
  (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ') (hh : 0 < activityRadius c gbar)

theorem StepLine.bare_eq_principal {ho : Odd L} {u : StepInput σ hσ}
    {K w : ∀ X, Activity σ hσ X} (T : StepLine M ho u K w y)
    (hw : SupportedOnPolymers L 0 (fun X => w X))
    (hy : ∀ X, y ∉ X → ∀ φ, w X φ = 0) (hz : IsPoly L 1 Z) :
    T.bare Z = principalMap ho e D.cov M.P u.g u.m y w Z := by
  funext φ
  rw [T.bare_formula hy hz,principalSum,principalMap]
  let S := markFibre L y Z
  have hs (X) (hx : X ∈ S) : X ⊆ kids L Z := mem_powerset.mp (mem_filter.mp hx).1
  let ψ := shrinkField ho (scalingDimension e) (X := kids L Z)
    (fun _ h => (mem_kids ho (i := 0) hz.2).mp h) φ
  let F (X : Finset Blk) := (∫ ζ, readSub w X (restrictSmooth σ hσ _ ζ + ψ) ∂M.P) *
      ∏ l ∈ kids L Z \ X, singleWeight u.g u.m (ctAt L e D.cov) l ψ
  change ∑ X ∈ S, F X = _
  have hf (X) (hx : X ∈ S) (hn : ¬ IsPoly L 0 X) : F X = 0 := by
    simp only [F,readSub,dif_pos (hs X hx),hw X hn,integral_zero,zero_mul]
  rw [← sum_filter_of_ne (p := IsPoly L 0) (fun X hx hn => by
    by_contra h; exact hn (hf X hx h))]
  refine sum_congr rfl fun X hx => ?_
  have h := hs X (mem_filter.mp hx).1
  have hu (x) (h' : x ∈ X) := (mem_kids ho (i := 0) hz.2).mp (h h')
  unfold F ψ
  rw [uncovered_eq ho e D.cov _ _ hz.2 h,principalTerm,dif_pos hu]
  simp only [readSub,dif_pos h,map_add,restrictField_restrictSmooth,meanMark]
  rfl

def starExpense (r t κ : ℝ) (w : ∀ X, Activity σ hσ X) (X : Finset Blk) :=
  zeroFieldNorm t (w X) + ENNReal.ofReal ((t/r)^9) * fieldNorm r κ (w X)

include H hk ha hh in
theorem LocalEstimates.principal_term (ho : Odd L) (hd : 0 ≤ scalingDimension e)
    {k : ℝ} (hr : 2*κ * (L:ℝ)^(1-2*scalingDimension e) ≤ k)
    (hg : 0 < gbar) {g m : ℂ} (hc : InCouplingRange A gbar (1/6) g m)
    (w : ∀ X, Activity σ hσ X)
    (hf : globalFieldNorm L 0 0 (activityRadius c gbar) κ (fun X => w X) ≠ ⊤)
    (ht : globalZeroNorm L 0 0 (referenceRadius L e) (fun X => w X) ≠ ⊤)
    (hz : IsPoly L 1 Z) (hx : X ∈ legalFibre L y Z) :
    let h := activityRadius c gbar
    let t := referenceRadius L e
    let F := principalTerm ho e D.cov M.P g m w Z X
    Regular F ∧ fieldNorm h k F ≤ (2^X.card * 2^Z.card) * fieldNorm h κ (w X) ∧
      zeroFieldNorm t F ≤ (2^X.card * 2^Z.card) * (ENNReal.ofReal K₀ * starExpense h t κ w X) := by
  intro h t F
  obtain ⟨hm,hX⟩ := mem_filter.mp hx
  have hu (x) (h' : x ∈ X) : up (L := L) x ∈ Z :=
    (mem_filter.mp hm).2.2 ▸ mem_image_of_mem _ h'
  obtain ⟨hr₁,hf₁,ht₁⟩ := H.mean_scaled hk ha hh ho hd hr hu hX hz (w X)
    (ne_top_of_le_ne_top hf (le_polymerNorm ho.pos le_rfl hX _))
    (ne_top_of_le_ne_top ht (le_polymerNorm ho.pos le_rfl hX _))
  obtain ⟨hr₂,h₂⟩ := H.uncovered_bounds hk ha ho hg hc hz X
  have ht₀ : 0 ≤ t := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hF : F = fun φ => meanMark M.P (w X) (shrinkField ho (scalingDimension e) hu φ) *
      uncovered L e D.cov g m X φ := funext fun _ => dif_pos hu
  rw [hF]
  refine ⟨hr₁.mul hr₂,?_,?_⟩
  · exact (fieldNorm_mul_bounded hr₁ hr₂ hh.le k (fun φ => (h₂ φ).1)).trans
      ((mul_le_mul_of_nonneg_right hf₁ zero_le).trans_eq (mul_right_comm ..))
  · refine (fieldJet_mul_le hr₁ hr₂ ht₀ 0).trans
      ((mul_le_mul ht₁ (h₂ 0).2 zero_le zero_le).trans_eq ?_)
    unfold starExpense
    ac_rfl

include H hk ha hh in
theorem LocalEstimates.principal (ho : Odd L) (hl : (4096:ℝ)^9 ≤ L)
    (hd : 0 ≤ scalingDimension e) {k : ℝ} (hr : 2*κ * (L:ℝ)^(1-2*scalingDimension e) ≤ k)
    (hg : 0 < gbar) {g m : ℂ} (hc : InCouplingRange A gbar (1/6) g m)
    (y : Blk) (w : ∀ X, Activity σ hσ X)
    (hf : globalFieldNorm L 0 0 (activityRadius c gbar) κ (fun X => w X) ≠ ⊤)
    (ht : globalZeroNorm L 0 0 (referenceRadius L e) (fun X => w X) ≠ ⊤)
    {q : ℝ} (hq : q ≤ 10) :
    let h := activityRadius c gbar
    let t := referenceRadius L e
    let F := principalMap ho e D.cov M.P g m y w
    let n := globalFieldNorm L 0 0 h κ (fun X => w X)
    let s := globalZeroNorm L 0 0 t (fun X => w X)
    (∀ Z, IsPoly L 1 Z → Regular (F Z)) ∧
    globalFieldNorm L 1 q h k F ≤ ENNReal.ofReal ((4096:ℝ)^8) * n ∧
    globalZeroNorm L 1 q t F ≤ ENNReal.ofReal ((4096:ℝ)^8) * ENNReal.ofReal K₀ *
      (s + ENNReal.ofReal ((t/h)^9) * n) := by
  intro h t F n s
  let U := principalTerm ho e D.cov M.P g m w
  have hU (Z) (hz : IsPoly L 1 Z) (X) (hx : X ∈ legalFibre L y Z) :=
    H.principal_term hk ha hh ho hd hr hg hc w hf ht hz hx
  refine ⟨fun Z hz => Regular.sum _ (fun X hx => (hU Z hz X hx).1),
    cover_cost ho hl hq y h (some k) U (fun X => fieldNorm h κ (w X))
      (fun Z hz X hx => ⟨(hU Z hz X hx).1,(hU Z hz X hx).2.1⟩),?_⟩
  refine (cover_cost ho hl hq y t none U (fun X => ENNReal.ofReal K₀ * starExpense h t κ w X)
    (fun Z hz X hx => ⟨(hU Z hz X hx).1,(hU Z hz X hx).2.2⟩)).trans ?_
  rw [polymerNorm_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  exact (polymerNorm_add_le L 0 0 (fun X => zeroFieldNorm t (w X))
    (fun X => ENNReal.ofReal ((t/h)^9) * fieldNorm h κ (w X))).trans_eq (by
      rw [polymerNorm_mul]; rfl)

end
end ConformalPhi4.BMS
