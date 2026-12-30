import ConformalPhi4.WardActivityTrace

/-! §3.1. The extraction polynomial, crossing factors and vacuum normalization. -/

open MeasureTheory Finset Filter
namespace ConformalPhi4.BMS
noncomputable section
open Flow Flow.FC Tiling Classical Extraction
variable {σ L : ℕ} {hσ : 2 ≤ σ} {l : Blk} {K₁ e : ℝ}

private def tr0 (w : TraceSpace {l}) := readTrace w ⟨l,mem_singleton_self l⟩ (zeroIndex 2)

private def tr1 (w : TraceSpace {l}) (ν : Fin 3) :=
  readTrace w ⟨l,mem_singleton_self l⟩ ⟨Pi.single ν 1,mem_mi.mpr (by fin_cases ν <;> simp)⟩

theorem TraceBound.extractQ_regular (B : TraceBound σ hσ {l}) (D : CovarianceData K₁ σ L e)
    (hL : 0 < L) (g : ℂ) (W : Finset Blk) :
    Regular (extractQ (hσ := hσ) (l := l) L (scalingDimension e) D.cov g W) := by
  let c := (D.cov.Cp 0 : ℂ)
  let f := fun w : TraceSpace {l} => g^2 * ∫ y in cb l,
    let t := (tr0 w y : ℂ)
    36 * (covarianceSection L (scalingDimension e) D.cov 2 W y : ℂ) * (t^4 - 6*c*t^2 + 3*c^2) +
    48 * (covarianceSection L (scalingDimension e) D.cov 3 W y : ℂ) * (t^2-c) +
    12 * (covarianceSection L (scalingDimension e) D.cov 4 W y : ℂ)
  have he : extractQ (hσ := hσ) (l := l) L (scalingDimension e) D.cov g W =
      fun φ => f (traces σ hσ _ φ) := by
    funext φ
    refine congrArg (g^2 * ·) (setIntegral_congr_fun (cb_meas l) fun y hy => ?_)
    simp only [tr0,blockValue,read_traces φ ⟨l,mem_singleton_self l⟩ _ (cb_sub_cube hy),c]
  rw [he]
  apply B.of_traces
  have hc (j : ℕ) : SmoothBounded (volume.restrict (cb l))
      (fun (_ : TraceSpace {l}) y => (covarianceSection L (scalingDimension e) D.cov j W y : ℂ)) := by
    apply SmoothBounded.const_fun
    refine memLp_top_of_bound
      (Complex.continuous_ofReal.measurable.comp (covarianceSection_measurable D j W)).aestronglyMeasurable
      (∫ z, ‖covariancePower L (scalingDimension e) D.cov j z‖)
      (Eventually.of_forall fun y => (Complex.norm_real _).trans_le (covarianceSection_bound D hL j W y))
  have ht : SmoothBounded (volume.restrict (cb l))
      (fun w : TraceSpace {l} => fun y => (tr0 w y : ℂ)) :=
    trace_smooth _ _ id continuous_id (fun _ hy => cb_sub_cube hy)
  have h₄ := ((ht.pow 4).sub ((SmoothBounded.const (6*c)).mul (ht.pow 2))).add
    (SmoothBounded.const (3*c^2))
  have h₂ := (ht.pow 2).sub (SmoothBounded.const c)
  have hf := ((((SmoothBounded.const 36).mul (hc 2)).mul h₄).add
    (((SmoothBounded.const 48).mul (hc 3)).mul h₂)).add ((SmoothBounded.const 12).mul (hc 4))
  exact contDiff_const.mul hf.integral

theorem TraceBound.localExtractR_regular (B : TraceBound σ hσ {l}) (hL : Odd L)
    (d : ℝ) (W : Finset Blk) (a : Finset Blk → Fin 6 → ℂ) :
    Regular (localExtractR (hσ := hσ) (l := l) L d W a) := by
  unfold localExtractR
  refine Regular.sum _ fun X _ => Regular.sum _ fun x hx => ?_
  have hu (y : E3) (hy : y ∈ cb x) : (L:ℝ)⁻¹ • y ∈ cube l.pos := by
    rw [← (mem_filter.mp hx).2]
    exact cb_sub_cube (shrink_cb hL x ⟨y,hy,rfl⟩)
  let f := fun w : TraceSpace {l} => ∫ y in cb x, extractionPolynomial (a X)
    ((L:ℝ)^(-d) * tr0 w ((L:ℝ)⁻¹ • y)) (fun ν => (L:ℝ)^(-d-1) * tr1 w ν ((L:ℝ)⁻¹ • y))
  have he : (fun φ : Field σ hσ {l} => ∫ y in cb x, extractionPolynomial (a X)
      ((L:ℝ)^(-d) * blockValue φ ((L:ℝ)⁻¹ • y))
      (fun ν => (L:ℝ)^(-d-1) * blockPartial φ ν ((L:ℝ)⁻¹ • y))) =
      fun φ => f (traces σ hσ _ φ) := by
    funext φ
    refine setIntegral_congr_fun (cb_meas x) fun y hy => ?_
    simp only [tr0,tr1,blockValue,blockPartial,read_traces φ ⟨l,mem_singleton_self l⟩ _ (hu y hy)]
  rw [he]
  apply B.of_traces
  have ht (b : {b // b ∈ mi 2}) := trace_smooth (X := {l}) (l := x)
    ⟨l,mem_singleton_self _⟩ b _ (continuous_const_smul _) hu
  have hv := (SmoothBounded.const (((L:ℝ)^(-d):ℝ):ℂ)).mul (ht (zeroIndex 2))
  have hp (ν : Fin 3) := (SmoothBounded.const (((L:ℝ)^(-d-1):ℝ):ℂ)).mul
    (ht ⟨Pi.single ν 1, mem_mi.2 (by fin_cases ν <;> simp)⟩)
  have hs := SmoothBounded.sum (univ : Finset (Fin 3)) (fun ν _ =>
    ((SmoothBounded.const (a X (ν.castAdd 3+2))).mul hv).mul (hp ν))
  have hf := ((((SmoothBounded.const (a X 0)).mul (hv.pow 4)).add
    ((SmoothBounded.const (a X 1)).mul (hv.pow 2))).add hs).add (SmoothBounded.const (a X 5))
  simp only [f,extractionPolynomial, Complex.ofReal_mul]
  exact hf.integral

theorem TraceBound.extract_regular (B : TraceBound σ hσ {l}) (D : CovarianceData K₁ σ L e)
    (hL : Odd L) (g : ℂ) (W : Finset Blk) (a : Finset Blk → Fin 6 → ℂ) :
    Regular (extractF₁ (hσ := hσ) (l := l) L (scalingDimension e) D.cov g W a) :=
  ((B.extractQ_regular D hL.pos g W).add (B.localExtractR_regular hL _ W a)).sub
    (Regular.const _)

variable {Z : Finset Blk}

theorem extractionFor_regular (D : Cov) (g m : ℂ) (K : ∀ X, Activity σ hσ X)
    (F₀ : Finset Blk → Blk → ℂ) (F₁ : ∀ (_W : Finset Blk) (l : Blk), Field σ hσ {l} → ℂ)
    (ht : ∀ l ∈ Z, TraceBound σ hσ {l}) (hf : ∀ W, ∀ l ∈ Z, Regular (F₁ W l)) :
    Regular (extractionFor L e D g m K F₀ F₁ Z) := by
  let v := fun l (φ : Field σ hσ Z) => if hl : l ∈ Z then Complex.exp
    (-coarsePotential L e D g m (restrictField (singleton_subset_iff.mpr hl) φ)) else 1
  let k := fun X (φ : Field σ hσ Z) => if hX : X ⊆ Z then K X (restrictField hX φ) else 0
  let f := fun W l (φ : Field σ hσ Z) => if hl : l ∈ Z then
    F₀ W l + F₁ W l (restrictField (singleton_subset_iff.mpr hl) φ) else 0
  have hv (l) : Regular (v l) := by
    unfold v
    by_cases hl : l ∈ Z
    · simp only [dif_pos hl,coarsePotential]
      exact (((ht l hl).potential_regular MeasurableSet.univ _ _ _).restrict _).neg.exp
    · simp only [dif_neg hl]; exact Regular.const _
  have hk (X) : Regular (k X) := by
    unfold k
    by_cases hX : X ⊆ Z
    · simp only [dif_pos hX]
      exact (show Regular (K X).toFun from ⟨K X,rfl⟩).restrict _
    · simp only [dif_neg hX]; exact Regular.const _
  have h (W l) : Regular (f W l) := by
    unfold f
    by_cases hl : l ∈ Z
    · simp only [dif_pos hl]; exact (Regular.const _).add ((hf W l hl).restrict _)
    · simp only [dif_neg hl]; exact Regular.const _
  unfold extractionFor
  by_cases hz : IsPoly L 1 Z
  · simp only [if_pos hz,extractStep,extr,Extraction.act]
    refine (Regular.const _).mul (Regular.sum _ fun C _ => ?_)
    unfold term
    by_cases ho : Valid (Tch L) C
    · simp only [if_pos ho,Kt,Jp,Extraction.act]
      refine ((Regular.prod _ fun l _ => (hv l).mul
        (Regular.prod _ fun W _ => (h W l).exp)).mul (Regular.prod _ fun Y _ => ?_)).mul
        (Regular.prod _ fun W _ => (Regular.prod _ fun l _ => (h W l).neg.exp).sub (Regular.const _))
      exact (hk Y).sub ((Regular.prod _ fun l _ => hv l).mul
        (Regular.sum _ fun S _ => Regular.prod _ fun W _ =>
          (Regular.prod _ fun l _ => (h W l).exp).sub (Regular.const _)))
    · simp only [if_neg ho]; exact Regular.const _
  · simp only [if_neg hz]; exact Regular.const _

end
end ConformalPhi4.BMS
