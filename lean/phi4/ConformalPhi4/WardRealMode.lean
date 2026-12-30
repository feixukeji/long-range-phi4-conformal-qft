import ConformalPhi4.WardRealActivity

/-! The scalar coefficient functionals take real values on real inputs. -/
open MeasureTheory Finset Filter
open scoped ComplexConjugate ENNReal Pointwise
namespace ConformalPhi4.BMS.Reality
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 900000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk} {g m : ℂ} {u : StepInput σ hσ}
  {K₁ e : ℝ} {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D}
open Projection
variable {f V : Field σ hσ X → ℂ} (hf : ∀ φ, conj (f φ) = f φ)
  (hv : ∀ φ, conj (V φ) = V φ)

include hf hv

lemma match_real : conj (matchZero f V) = matchZero f V := by
  rw [matchZero,map_mul,← Complex.exp_conj,hf,hv]

lemma residual_real (φ) : conj (Projection.residual f V φ) = Projection.residual f V φ := by
  rw [Projection.residual,map_sub,map_mul,hf,match_real hf hv,← Complex.exp_conj,map_neg,hv]

lemma first_real : conj (firstCoef f V) = firstCoef f V := by
  have h := real_jet hf 0 1 (fun _ => Spatial.one σ hσ X)
  rw [iteratedFDeriv_one_apply] at h
  rw [firstCoef,map_mul,← Complex.exp_conj,hv,h]

lemma second_real : conj (secondCoef f V) = secondCoef f V := by
  rw [secondCoef,map_div₀,map_mul,← Complex.exp_conj,hv,map_ofNat,Projection.diag,real_jet hf]

lemma fourth_real : conj (fourthCoef f V) = fourthCoef f V := by
  rw [fourthCoef,map_div₀,map_mul,← Complex.exp_conj,hv,map_ofNat,Projection.diag,real_jet hf]

lemma cross_real (z : E3) (i : Fin 3) : conj (crossCoef z f V i) = crossCoef z f V i := by
  have h := real_jet hf 0 2 ![Spatial.one σ hσ X,Spatial.axis σ hσ X z i]
  simp only [second_apply,Matrix.cons_val_zero,Matrix.cons_val_one] at h
  rw [crossCoef,map_mul,← Complex.exp_conj,hv,h]

lemma quadratic_real (x : X) {z : E3} (hz : z ∈ cube x.val.pos) (φ) :
    conj (quadratic x hz f V φ) = quadratic x hz f V φ := by
  simp only [quadratic,map_add,map_mul,map_pow,map_sum,cross_real hf hv,second_real hf hv,
    Projection.read,Complex.conj_ofReal]

lemma last_real : conj (lastCoef V f) = lastCoef V f := by
  unfold lastCoef
  split_ifs with hx
  · refine fourth_real (fun φ => ?_) hv
    rw [afterTwo,peel,map_sub,map_mul,← Complex.exp_conj,map_neg,hv,residual_real hf hv,
      quadratic_real (residual_real hf hv) hv]
  exact map_zero _

theorem mode_real (j : Mode) (v : ℝ) : conj (j.localValue v f V) = j.localValue v f V := by
  cases j <;> simp only [Mode.localValue,map_add,map_mul,map_pow,map_ofNat,Complex.conj_ofReal,
    match_real hf hv,first_real hf hv,second_real (residual_real hf hv) hv,last_real hf hv]

omit hf hv in
theorem total_real {F U : RemainderData σ hσ} (hF : RealData F) (hU : RealData U)
    (L : ℕ) (j : Mode) (v : ℝ) : conj (j.total L v F U) = j.total L v F U := by
  rw [Mode.total,map_sum]
  exact sum_congr rfl fun X _ => mode_real (hF X) (hU X) j v

end
end ConformalPhi4.BMS.Reality
