import ConformalPhi4.BMS.Local
import ConformalPhi4.BMS.AnalyticJet

/-! 沿参数直线的初始活动度。核的线性关系首先在 L∞ 等价类中验证，
再沿差变量拉回，因而不需要同时选择所有 z 的逐点代表。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Order.Line
open Flow Flow.FC Tiling Classical QEstimate
open private potential_add from ConformalPhi4.BMSPotentialUpdate
open private dilate_data_ae from ConformalPhi4.BMSKernel
noncomputable section
set_option maxHeartbeats 1200000
variable {σ L i : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} {B : ℝ} {D : Sm}
local notation "V" => Field σ hσ X

lemma potential_parameter (g m : ℂ → ℂ) (b : ℝ) (φ : V) {z : ℂ}
    (hg : DifferentiableAt ℂ g z) (hm : DifferentiableAt ℂ m z) :
    DifferentiableAt ℂ (fun w => potential Set.univ (g w) (m w) b φ) z := by
  have hs (t g m : ℂ) : potential Set.univ (t*g) (t*m) b φ =
      t * potential Set.univ g m b φ := by
    simp only [potential,mul_sum,← integral_const_mul]
    exact sum_congr rfl fun _ _ => integral_congr_ae (ae_of_all _ fun _ => by dsimp; ring)
  have h (w) : potential Set.univ (g w) (m w) b φ =
      g w * potential Set.univ 1 0 b φ + m w * potential Set.univ 0 1 b φ := by
    rw [← hs,← hs,potential_add]
    simp
  simp_rw [h]
  exact (hg.mul_const _).add (hm.mul_const _)

lemma rep_affine (w v : WeightedKernels) (z : ℂ) (p : Fin 3) :
    ∀ᵐ x : R3, (w + z • v).rep p x = w.rep p x + z * v.rep p x := by
  filter_upwards [Lp.coeFn_add (w.data p) (z • v.data p), Lp.coeFn_smul z (v.data p)]
    with x hx hy
  have he : (w + z • v).data p x = w.data p x + z*v.data p x := by
    change (w.data p + z • v.data p) x = _
    rw [hx,Pi.add_apply,hy]
    rfl
  unfold WeightedKernels.rep
  by_cases ha : x ∈ Metric.ball (0:R3) 1
  · simp only [Set.indicator_of_mem ha,he,Complex.real_smul]
    ring
  · simp [ha]

private lemma wick_affine (w v : WeightedKernels) (z : ℂ) (φ : V) :
    ∀ᵐ q ∂volume.restrict (tX X), wick D (w+z • v) φ q = wick D w φ q + z * wick D v φ q := by
  have hd : Measure.QuasiMeasurePreserving delta (volume : Measure Pair) volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.comp
      (measurePreserving_sub_prod (volume : Measure E3) volume).quasiMeasurePreserving
  have ht := (PiLp.volume_preserving_toLp (ι := Fin 3)).quasiMeasurePreserving.comp hd
  have hv (p) : ∀ᵐ q ∂volume.restrict (tX X),
      kernel (w+z • v) p (delta q) = kernel w p (delta q) + z * kernel v p (delta q) := by
    filter_upwards [ae_restrict_of_ae (ht.ae (rep_affine w v z p))] with q hq
    simp only [Function.comp_apply] at hq
    rw [kernel,kernel,kernel,hq]
    ring
  filter_upwards [hv 0,hv 1,hv 2] with q h₀ h₁ h₂
  simp only [wick,h₀,h₁,h₂]
  ring

lemma wick_integrable (hs : 4 ≤ σ) (hl : 0 < L) (hx : IsPoly L i X)
    (hc : CovBound B D) (he : EvenCov D) (w : WeightedKernels) (φ : V) :
    Integrable (fun q => weight 1 q * wick D w φ q) (volume.restrict (tX X)) := by
  let b := max 1 (max B w.kernelNorm)
  have hb : 1 ≤ b := le_max_left _ _
  have hB : B ≤ b := (le_max_left _ _).trans (le_max_right _ _)
  have hw : w.kernelNorm ≤ b := (le_max_right _ _).trans (le_max_right _ _)
  have hc' : CovBound b D := fun a ha x hx => (hc a ha x hx).trans hB
  let r := max 1 (directionNorm σ hσ X φ)
  let s : Scale V := ⟨directionNorm σ hσ X,φ,1,0,24*b,r,by linarith,by norm_num; linarith,
    le_max_left _ _,le_max_right _ _,le_max_left _ _⟩
  obtain ⟨F,hF,_⟩ := wick_poly (trace_bound_uniform hs) hl hx hb hw hc' he
    (s := s) rfl le_rfl
  have ht := weight_int 1 X
  have hi : Integrable (fun q => weight 1 q * F φ q) (volume.restrict (tX X)) := by
    refine (ht.norm.mul_const ‖F φ‖).mono'
      (ht.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [ae_top (F φ)] with q hq
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hq (norm_nonneg _)
  exact hi.congr ((EventuallyEq.rfl).mul (hF φ))

theorem q_affine (hs : 4 ≤ σ) (hl : 0 < L) (hx : IsPoly L i X)
    (hc : CovBound B D) (he : EvenCov D) (w v : WeightedKernels) (z g : ℂ) (φ : V) :
    localQ L i g D (w+z • v) φ =
      g^2 * (localQ L i 1 D w φ + z * localQ L i 1 D v φ) := by
  rw [q_integral hx,q_integral hx,q_integral hx,← integral_const_mul,
    ← integral_add (wick_integrable hs hl hx hc he w φ)
      ((wick_integrable hs hl hx hc he v φ).const_mul z),← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [wick_affine (D := D) w v z φ] with q hq
  simp only [weight,hq]
  ring

lemma dilate_affine (w v : WeightedKernels) {l : ℝ} (hl : 1 ≤ l) (d : ℝ) (z : ℂ) :
    (w+z • v).dilate l d hl = w.dilate l d hl + z • v.dilate l d hl := by
    apply weighted_ext
    funext p
    apply Lp.ext
    have hm := Measure.quasiMeasurePreserving_smul (volume : Measure R3) (zero_lt_one.trans_le hl).ne'
    have ha : ∀ᵐ x : R3, (w+z • v).data p x = w.data p x + z*v.data p x := by
      filter_upwards [Lp.coeFn_add (w.data p) (z • v.data p), Lp.coeFn_smul z (v.data p)]
        with x hx hy
      change (w.data p + z • v.data p) x = _
      rw [hx,Pi.add_apply,hy]
      rfl
    change ((w+z • v).dilate l d hl).data p =ᵐ[volume]
      (⇑((w.dilate l d hl).data p + z • (v.dilate l d hl).data p))
    filter_upwards [dilate_data_ae hl d (w+z • v) p, dilate_data_ae hl d w p,
      dilate_data_ae hl d v p, hm.ae ha, Lp.coeFn_add ((w.dilate l d hl).data p)
        (z • (v.dilate l d hl).data p),Lp.coeFn_smul z ((v.dilate l d hl).data p)]
      with x hu hw hv h h₁ h₂
    rw [hu,h₁,Pi.add_apply,h₂,Pi.smul_apply,hw,hv]
    simp only [WeightedKernels.dilatedData,h,smul_eq_mul,Complex.real_smul]
    ring

theorem input_entire {K ε : ℝ} (D : CovarianceData K σ L ε) (hs : 4 ≤ σ)
    (hl : 0 < L) (hx : IsPoly L 0 X) (u v : StepInput σ hσ) (φ : V) :
    Differentiable ℂ (fun z => stepInputK L 0 D.C (affineInput u v z) X φ) := by
  have hc : CovBound K D.C := fun a ha x hy => (D.shortDistance a ha x hy).1
  have he : EvenCov D.C := D.reflection_C
  intro z
  have h := potential_parameter (fun w => u.g + w*v.g) (fun w => u.m+w*v.m)
    ((D.C:E3 → ℝ) 0) φ (z := z) (by fun_prop) (by fun_prop)
  simp only [stepInputK,affineInput,q_affine hs hl hx hc he]
  exact (DifferentiableAt.mul (by fun_prop) h.neg.cexp).add (by fun_prop)

end
end ConformalPhi4.BMS.Order.Line
