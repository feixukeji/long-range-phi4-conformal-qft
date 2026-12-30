import ConformalQFT.Hilbert

/-! Integration of a continuous positive kernel. On compact sets the
double integral is the squared norm of a single vector integral. -/
open MeasureTheory Set Filter Topology Matrix Finset
open scoped InnerProductSpace ComplexOrder ComplexConjugate
namespace ConformalQFT
noncomputable section
set_option maxHeartbeats 1200000

namespace PositiveIntegral

variable {ι : Type} [Fintype ι]

lemma complex_matrix (B : ι → ι → ℝ) (hs : ∀ i j, B i j = B j i)
    (hp : ∀ a : ι → ℝ, 0 ≤ ∑ i, ∑ j, a i * a j * B i j) :
    (Matrix.of fun i j => (B i j : ℂ)).PosSemidef := by
  refine psd_of_re ?_ (fun a => ?_)
  · ext i j
    simp [hs i j]
  · have h := add_nonneg (hp (fun i => (a i).re)) (hp (fun i => (a i).im))
    rw [← sum_add_distrib] at h
    refine h.trans_eq ?_
    simp only [quadratic,Complex.re_sum,of_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp [Complex.mul_re]
    ring

lemma bilinear (B : ι → ι → ℝ) (hs : ∀ i j, B i j = B j i)
    (hp : ∀ a : ι → ℝ, 0 ≤ ∑ i, ∑ j, a i * a j * B i j)
    {n : ℕ} (x : Fin n → ι → ℝ) :
    (Matrix.of fun i j => ((∑ u, ∑ v, x i u * x j v * B u v : ℝ) : ℂ)).PosSemidef := by
  refine complex_matrix _ ?_ (fun a => ?_)
  · intro i j
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [hs,mul_comm (x i v)]
  refine (hp (fun u => ∑ i, a i * x i u)).trans_eq ?_
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  simp_rw [show ∀ v, (∑ u, ∑ j, ∑ i, a i * x i u * (a j * x j v) * B u v) =
      ∑ j, ∑ u, ∑ i, a i * x i u * (a j * x j v) * B u v from fun v => sum_comm]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [show ∀ v, (∑ u, ∑ i, a i * x i u * (a j * x j v) * B u v) =
      ∑ i, ∑ u, a i * x i u * (a j * x j v) * B u v from fun v => sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma exp_kernel (B : ι → ι → ℝ) (hs : ∀ i j, B i j = B j i)
    (hp : ∀ a : ι → ℝ, 0 ≤ ∑ i, ∑ j, a i * a j * B i j)
    (F : (ι → ℝ) → ℂ) (n : ℕ) (x : Fin n → ι → ℝ) :
    (Matrix.of fun i j => conj (F (x i)) * F (x j) *
      (Real.exp (∑ u, ∑ v, x i u * x j v * B u v) : ℂ)).PosSemidef := by
  have h := bilinear B hs hp x
  refine psd_of_re ?_ fun a => ?_
  · ext i j
    have he := h.1.apply i j
    simp only [of_apply,Complex.star_def,Complex.conj_ofReal] at he
    simp only [conjTranspose_apply,of_apply,Complex.star_def,map_mul,starRingEnd_self_apply,
      Complex.conj_ofReal]
    rw [Complex.ofReal_exp,Complex.ofReal_exp,he]
    ring
  have hq := schur_exp h (fun i => a i * F (x i))
  refine (Complex.nonneg_iff.mp hq).1.trans_eq (congrArg Complex.re ?_)
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [of_apply,map_mul,Complex.ofReal_exp]
  ring

variable {E : Type} [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [IsLocallyFiniteMeasure μ]

omit [ProperSpace E] [MeasurableSpace E] [BorelSpace E] in
lemma continuous_vectors {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {v : E → H} {K : E × E → ℂ} (hc : Continuous K) (hv : ∀ x y, ⟪v x,v y⟫_ℂ = K (x,y)) :
    Continuous v := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have h : Continuous (fun y => ‖v y - v x‖^2) := by
    simp_rw [norm_sub_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), hv]
    fun_prop
  have ht := h.sqrt.tendsto x
  simp only [Real.sqrt_sq (norm_nonneg _),sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,Real.sqrt_zero] at ht
  exact tendsto_iff_norm_sub_tendsto_zero.mpr ht

theorem nonneg [SigmaFinite μ] (K : E × E → ℂ) (hc : Continuous K)
    (hp : ∀ (n : ℕ) (x : Fin n → E), (Matrix.of fun i j => K (x i,x j)).PosSemidef) :
    0 ≤ ∫ z, K z ∂μ.prod μ := by
  by_cases hi : Integrable K (μ.prod μ)
  swap
  · rw [integral_undef hi]
  obtain ⟨H,h₁,h₂,h₃,v,_,hv⟩ := realize_kernel (fun x y => K (x,y)) hp
  let _ : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
  have hvc := continuous_vectors hc hv
  let B (n : ℕ) := Metric.closedBall (0:E) n
  let P (n : ℕ) := B n ×ˢ B n
  have hm (n) : MeasurableSet (P n) :=
    measurableSet_closedBall.prod measurableSet_closedBall
  have ht : Tendsto (fun n => ∫ z, (P n).indicator K z ∂μ.prod μ)
      atTop (𝓝 (∫ z, K z ∂μ.prod μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖K z‖)
      (fun n => hi.aestronglyMeasurable.indicator (hm n)) hi.norm
      (fun n => ae_of_all _ fun z => norm_indicator_le_norm_self _ _) ?_
    refine ae_of_all _ fun z => tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (max ‖z.1‖ ‖z.2‖))] with n hn
    exact (indicator_of_mem (show z ∈ P n from
      ⟨mem_closedBall_zero_iff.mpr (le_max_left _ _ |>.trans hn),
       mem_closedBall_zero_iff.mpr (le_max_right _ _ |>.trans hn)⟩) K).symm
  refine nonneg_limit ht (Eventually.of_forall fun n => ?_)
  have hv' : IntegrableOn v (B n) μ :=
    hvc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  rw [integral_indicator (hm n),setIntegral_prod K hi.integrableOn]
  simp_rw [← hv, integral_inner hv']
  let w := ∫ x in B n, v x ∂μ
  have he (x) : ⟪v x,w⟫_ℂ = conj ⟪w,v x⟫_ℂ := (inner_conj_symm _ _).symm
  change 0 ≤ ∫ x in B n, ⟪v x,w⟫_ℂ ∂μ
  simp_rw [he]
  rw [integral_conj,integral_inner hv']
  change 0 ≤ conj ⟪w,w⟫_ℂ
  rw [inner_self_eq_norm_sq_to_K]
  simp

end PositiveIntegral
end
end ConformalQFT
