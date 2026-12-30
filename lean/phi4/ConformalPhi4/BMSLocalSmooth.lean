import ConformalPhi4.BMSTraceBound

/-! B3、B4 和 B11 的泛函在块 Sobolev 场上的光滑性。 -/
open Finset MeasureTheory
open scoped ENNReal
namespace ConformalPhi4.BMS
open Flow Flow.FC Tiling Classical
noncomputable section

variable {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} {l : Blk}

theorem jet_restrict {K : Field σ hσ X → ℂ} (hs : ContDiff ℝ 9 K) {h : ℝ} (hh : 0 < h)
    (φ f : Sm) (hf : ∀ x ∈ X, C2 x.pos f ≤ h) :
    ENNReal.ofReal (JetK.J (fun t : ℝ => K (restrictSmooth σ hσ X (φ + t • f))) 0) ≤
      fieldJet h K (restrictSmooth σ hσ X φ) := by
  simpa only [JetK.J, JetK.nj, JetN.Jn, map_add, map_smul, fieldJet] using
    diagonalJet_le_activityJet (directionNorm σ hσ X) hh hs
      (restrictSmooth σ hσ X φ) (restrictSmooth σ hσ X f)
      (directionNorm_restrict_le f hh.le hf) (n := 6) (by decide)

theorem TraceBound.potential_smooth (B : TraceBound σ hσ X)
    {Y : Set E3} (hy : MeasurableSet Y) (g m : ℂ) (c : ℝ) :
    ContDiff ℝ 9 (potential (hσ := hσ) (X := X) Y g m c) := by
  unfold potential
  refine ContDiff.sum fun x _ => ?_
  have ht := B.trace (l := x.val) x (zeroIndex 2) id continuous_id (fun _ hy => cb_sub_cube hy)
  have h₂ := (ht.pow 2).sub (SmoothBounded.const (c : ℂ))
  have h₄ := ((ht.pow 4).sub ((SmoothBounded.const (6 * (c:ℂ))).mul (ht.pow 2))).add
    (SmoothBounded.const (3 * (c:ℂ)^2))
  have h := ((SmoothBounded.const g).mul h₄).add ((SmoothBounded.const m).mul h₂)
  have hw : Integrable (Y.indicator (fun _ => (1:ℂ))) (volume.restrict (cb x.val)) :=
    (integrable_const _).indicator hy
  have hi := h.weighted hw
  have he (f : E3 → ℂ) : (∫ y in cb x.val, Y.indicator (fun _ => (1:ℂ)) y * f y) =
      ∫ y in Y ∩ cb x.val, f y := by
    have heq : (fun y => Y.indicator (fun _ => (1:ℂ)) y * f y) = Y.indicator f := by
      funext y
      by_cases h : y ∈ Y <;> simp [h]
    rw [heq,integral_indicator hy,Measure.restrict_restrict hy]
  simp only [he, id_eq] at hi
  simpa only [wick4, wick2, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_pow] using hi

theorem TraceBound.localP_smooth (B : TraceBound σ hσ {l}) (g m : ℂ) (c ct : ℝ)
    (ζ : Field σ hσ {l}) : ContDiff ℝ 9 (localP g m c ct ζ) :=
  (((B.potential_smooth MeasurableSet.univ g m c).comp
    (contDiff_const.add contDiff_id)).neg.cexp).sub
    (B.potential_smooth MeasurableSet.univ g m ct).neg.cexp

variable {K₁ e : ℝ} {L : ℕ}

theorem TraceBound.extractQ_smooth (B : TraceBound σ hσ {l}) (D : CovarianceData K₁ σ L e)
    (hL : 0 < L) (g : ℂ) (W : Finset Blk) :
    ContDiff ℝ 9 (extractQ (hσ := hσ) (l := l) L (scalingDimension e) D.cov g W) := by
  let c := ((D.cov.Cp 0 : ℝ) : ℂ)
  have hc (j : ℕ) : SmoothBounded (volume.restrict (cb l))
      (fun (_ : Field σ hσ {l}) y => (covarianceSection L (scalingDimension e) D.cov j W y : ℂ)) := by
    apply SmoothBounded.const_fun
    refine memLp_top_of_bound
      (Complex.continuous_ofReal.measurable.comp (covarianceSection_measurable D j W)).aestronglyMeasurable
      (∫ z, ‖covariancePower L (scalingDimension e) D.cov j z‖) ?_
    exact Filter.Eventually.of_forall fun y => (Complex.norm_real _).trans_le
      (covarianceSection_bound D hL j W y)
  have ht : SmoothBounded (volume.restrict (cb l))
      (fun φ : Field σ hσ {l} => fun y => (blockValue φ y : ℂ)) :=
    B.trace _ _ id continuous_id (fun _ hy => cb_sub_cube hy)
  have h₄ := ((ht.pow 4).sub ((SmoothBounded.const (6*c)).mul (ht.pow 2))).add
    (SmoothBounded.const (3*c^2))
  have h₂ := (ht.pow 2).sub (SmoothBounded.const c)
  have hf := ((((SmoothBounded.const 36).mul (hc 2)).mul h₄).add
    (((SmoothBounded.const 48).mul (hc 3)).mul h₂)).add ((SmoothBounded.const 12).mul (hc 4))
  exact contDiff_const.mul hf.integral

theorem TraceBound.localExtractR_smooth (B : TraceBound σ hσ {l}) (hL : Odd L)
    (d : ℝ) (W : Finset Blk) (a : Finset Blk → Fin 6 → ℂ) :
    ContDiff ℝ 9 (localExtractR (hσ := hσ) (l := l) L d W a) := by
  unfold localExtractR
  refine ContDiff.sum fun X _ => ContDiff.sum fun x hx => ?_
  have hu (y : E3) (hy : y ∈ cb x) : (L:ℝ)⁻¹ • y ∈ cube l.pos := by
    rw [← (mem_filter.mp hx).2]
    exact cb_sub_cube (shrink_cb hL x ⟨y,hy,rfl⟩)
  have ht (b : {b // b ∈ mi 2}) := B.trace (l := x) ⟨l,mem_singleton_self _⟩ b _
    (continuous_const_smul _) hu
  have hv := (SmoothBounded.const (((L:ℝ)^(-d):ℝ):ℂ)).mul (ht (zeroIndex 2))
  have hp (ν : Fin 3) := (SmoothBounded.const (((L:ℝ)^(-d-1):ℝ):ℂ)).mul
    (ht ⟨Pi.single ν 1, mem_mi.2 (by fin_cases ν <;> simp)⟩)
  have hs := SmoothBounded.sum (univ : Finset (Fin 3)) (fun ν _ =>
    ((SmoothBounded.const (a X (ν.castAdd 3+2))).mul hv).mul (hp ν))
  have hf := ((((SmoothBounded.const (a X 0)).mul (hv.pow 4)).add
    ((SmoothBounded.const (a X 1)).mul (hv.pow 2))).add hs).add (SmoothBounded.const (a X 5))
  simp only [extractionPolynomial, Complex.ofReal_mul]
  exact hf.integral

theorem TraceBound.extract_smooth (B : TraceBound σ hσ {l}) (D : CovarianceData K₁ σ L e)
    (hL : Odd L) (g : ℂ) (W : Finset Blk) (a : Finset Blk → Fin 6 → ℂ) :
    ContDiff ℝ 9 (extractF₁ (hσ := hσ) (l := l) L (scalingDimension e) D.cov g W a) :=
  ((B.extractQ_smooth D hL.pos g W).add (B.localExtractR_smooth hL _ W a)).sub contDiff_const

end
end ConformalPhi4.BMS
