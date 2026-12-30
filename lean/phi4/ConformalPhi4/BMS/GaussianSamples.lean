import ConformalPhi4.BMS.GaussianSquare
import ConformalPhi4.BMS.GaussianDerivatives

/-! 正权求积公式下的协方差二次型。用带权行和控制算子范数，
从而平方指数矩的常数与采样点数无关。 -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal InnerProductSpace
namespace ConformalPhi4.BMS.GaussianSquare
open Flow Flow.FC
noncomputable section
set_option maxHeartbeats 800000

variable {P : Measure Sm} {T : Sm → Sm} {G : Sm}
    {ι : Type} [Fintype ι]

private lemma schur {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (A : ι → ι → ℝ)
    (v : EuclideanSpace ℝ ι) (hv : ‖v‖ = 1) {B : ℝ}
    (hr : ∀ i, ∑ j, w j * |A i j| ≤ B) (hc : ∀ i, ∑ j, w j * |A j i| ≤ B) :
    ∑ i, ∑ j, v i * √(w i) * (v j * √(w j)) * A i j ≤ B := by
  have hn : ∑ i, (v i)^2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq v
    rw [hv,one_pow] at h
    simpa only [Real.norm_eq_abs,sq_abs] using h.symm
  have row (a : ι → ι → ℝ) (ha : ∀ i, ∑ j, w j * |a i j| ≤ B) :
      ∑ i, ∑ j, (v i)^2 * (w j * |a i j|) ≤ B := by
    simp_rw [← Finset.mul_sum]
    calc
      _ ≤ ∑ i, (v i)^2 * B := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ha i) (sq_nonneg _)
      _ = _ := by rw [← sum_mul,hn,one_mul]
  calc
    _ ≤ ∑ i, ∑ j, ((v i)^2 * (w j * |A i j|) + (v j)^2 * (w i * |A i j|))/2 := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      apply (le_abs_self _).trans
      rw [abs_mul]
      have h : |v i * √(w i) * (v j * √(w j))| ≤ ((v i)^2*w j + (v j)^2*w i)/2 := by
        have H := sq_nonneg (v i * √(w j) - v j * √(w i))
        have H' := sq_nonneg (v i * √(w j) + v j * √(w i))
        rw [sub_sq,mul_pow,mul_pow,Real.sq_sqrt (hw i),Real.sq_sqrt (hw j)] at H
        rw [add_sq,mul_pow,mul_pow,Real.sq_sqrt (hw i),Real.sq_sqrt (hw j)] at H'
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans_eq (by ring)
    _ ≤ _ := by
      simp_rw [← sum_div,sum_add_distrib]
      have H := row (fun i j => A j i) hc
      rw [sum_comm] at H
      linarith only [row A hr,H]

def samples (x : ι → E3) (w : ι → ℝ) (T : Sm → Sm) (ζ : Sm) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => √(w i) * (T ζ : E3 → ℝ) (x i)

lemma samples_norm (x : ι → E3) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (ζ : Sm) :
    ‖samples x w T ζ‖^2 = ∑ i, w i * ((T ζ : E3 → ℝ) (x i))^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun i _ => ?_
  simp only [samples,WithLp.ofLp_toLp,Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt (hw i)]

private lemma samples_inner (x : ι → E3) (w : ι → ℝ) (v : EuclideanSpace ℝ ι) (ζ : Sm) :
    ⟪v, samples x w T ζ⟫_ℝ = ∑ i, v i * √(w i) * (T ζ : E3 → ℝ) (x i) := by
  rw [PiLp.inner_apply]
  refine sum_congr rfl fun i _ => ?_
  simp only [samples,WithLp.ofLp_toLp,Real.inner_apply]
  ring

omit [Fintype ι] in
private lemma samples_measurable (hm : Measurable T) (x : ι → E3) (w : ι → ℝ) :
    Measurable (samples x w T) :=
  (WithLp.measurable_toLp 2 _).comp (measurable_pi_lambda _ fun i =>
    ((ev_meas_at (x i)).comp hm).const_mul _)

private lemma samples_law (h : Stationary P T G) (hm : Measurable T)
    (x : ι → E3) (w : ι → ℝ) : HasGaussianLaw (samples x w T) P := by
  refine ⟨isGaussian_of_map_eq_gaussianReal fun l => ?_⟩
  obtain ⟨v,rfl⟩ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).surjective l
  rw [Measure.map_map (by fun_prop) (samples_measurable hm x w)]
  have he : (InnerProductSpace.toDual ℝ _ v) ∘ samples x w T =
      fun ζ => ∑ i, v i * √(w i) * (T ζ : E3 → ℝ) (x i) := funext (samples_inner x w v)
  rw [he]
  exact ⟨_,_,(h _ x (fun i => v i * √(w i))).1.map_eq_gaussianReal⟩

lemma Stationary.point (h : Stationary P T G) (x : E3) :
    HasGaussianLaw (fun ζ => (T ζ : E3 → ℝ) x) P ∧
    (∫ ζ, (T ζ : E3 → ℝ) x ∂P) = 0 ∧
    (∫ ζ, (T ζ : E3 → ℝ) x ^ 2 ∂P) = (G : E3 → ℝ) 0 := by
  simpa using h Unit (fun _ => x) (fun _ => 1)

theorem samples_bound [IsProbabilityMeasure P] (h : Stationary P T G) (hm : Measurable T)
    (x : ι → E3) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {a B : ℝ}
    (ha : 0 ≤ a) (hb : a * B ≤ 1 / 4)
    (hr : ∀ i, ∑ j, w j * |(G : E3 → ℝ) (x i - x j)| ≤ B)
    (hc : ∀ i, ∑ j, w j * |(G : E3 → ℝ) (x j - x i)| ≤ B) :
    (∫⁻ ζ, ENNReal.ofReal (Real.exp (a * ∑ i, w i * ((T ζ : E3 → ℝ) (x i))^2)) ∂P) ≤
      ENNReal.ofReal (Real.exp (4 * (a * ((∑ i, w i) * (G : E3 → ℝ) 0)))) := by
  have hz (v : EuclideanSpace ℝ ι) :
      (∫ ζ, ⟪v,samples x w T ζ⟫_ℝ ∂P) = 0 := by
    simp_rw [samples_inner]
    exact (h _ x _).2.1
  have hv (v : EuclideanSpace ℝ ι) (hu : ‖v‖ = 1) :
      a * (∫ ζ, ⟪v,samples x w T ζ⟫_ℝ ^ 2 ∂P) ≤ 1/4 := by
    simp_rw [samples_inner]
    rw [(h _ x (fun i => v i * √(w i))).2.2]
    exact (mul_le_mul_of_nonneg_left (schur hw (fun i j => (G : E3 → ℝ) (x i-x j))
      v hu hr hc) ha).trans hb
  have he := finite (samples_measurable hm x w) (samples_law h hm x w) hz ha hv
  simp_rw [samples_norm x hw] at he
  have hi (i : ι) := ((h.point (x i)).1.memLp_two.integrable_sq).const_mul (w i)
  rw [integral_finsetSum _ fun i _ => hi i] at he
  simp_rw [integral_const_mul,fun i => (h.point (x i)).2.2,← sum_mul] at he
  exact he

end
end ConformalPhi4.BMS.GaussianSquare
