import ConformalQFT.SpinSpecification
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Uniform truncation of the exterior field in mean. The counting
measure argument only uses summability of the couplings. -/
open MeasureTheory Set Filter Topology
namespace ConformalQFT.Lattice.Spec
open Griffiths
noncomputable section
set_option maxHeartbeats 1300000

variable {s M : ℝ} {E : Finset Site} {π : State} [IsProbabilityMeasure π]

def truncated (s h : ℝ) (E D : Finset Site) (σ : Spin) : Space E :=
  fun i => h + ∑ y ∈ D, outside s E σ i.val y

lemma continuous_truncated (s h : ℝ) (E D : Finset Site) :
    Continuous (truncated s h E D) := by
  refine continuous_pi fun i => continuous_const.add (continuous_finsetSum _ fun y _ => ?_)
  by_cases hy : y ∈ E
  · simp only [outside,if_pos hy]; exact continuous_const
  · simp only [outside,if_neg hy]; exact continuous_const.mul (continuous_apply y)

def weight (s M : ℝ) (x y : Site) := M * ‖coupling s (x-y)‖

lemma weight_sum (hs : s ∈ Ioo (0:ℝ) 1) (M : ℝ) (x : Site) :
    Summable (weight s M x) := by
  have hi : Function.Injective (fun y : Site => x-y) := fun _ _ h => sub_right_inj.mp h
  exact ((ferromagnetic hs).2.2.summable.norm.comp_injective hi).mul_left _

lemma measurable_outside (s : ℝ) (E : Finset Site) (x y : Site) :
    Measurable (fun σ => outside s E σ x y) := by
  by_cases hy : y ∈ E <;> simp only [outside,hy,if_true,if_false] <;> fun_prop

omit [IsProbabilityMeasure π] in
lemma outside_bound (hM : 0 ≤ M)
    (hb : ∀ z, Integrable (fun σ => σ z) π ∧ (∫ σ, ‖σ z‖ ∂π) ≤ M)
    (s : ℝ) (E : Finset Site) (x y : Site) :
    Integrable (fun σ => outside s E σ x y) π ∧
      (∫ σ, ‖outside s E σ x y‖ ∂π) ≤ weight s M x y := by
  by_cases hy : y ∈ E
  · simp only [outside,if_pos hy,norm_zero,integral_zero]
    exact ⟨integrable_zero _ _ _,mul_nonneg hM (norm_nonneg _)⟩
  simp only [outside,if_neg hy,norm_mul,integral_const_mul,weight]
  exact ⟨(hb y).1.const_mul _,(mul_le_mul_of_nonneg_left (hb y).2 (norm_nonneg _)).trans_eq
    (mul_comm ..)⟩

lemma summable_outside (hs : s ∈ Ioo (0:ℝ) 1) (hM : 0 ≤ M)
    (hb : ∀ z, Integrable (fun σ => σ z) π ∧ (∫ σ, ‖σ z‖ ∂π) ≤ M)
    (E : Finset Site) (x : Site) : ∀ᵐ σ ∂π, Summable (outside s E σ x) := by
  let f (p : Site × Spin) := outside s E p.2 x p.1
  have hm : Measurable f := by
    apply measurable_from_prod_countable_right
    exact fun y => measurable_outside s E x y
  have hp := outside_bound hM hb s E x
  have hi : Integrable f (Measure.count.prod π) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun y => (hp y).1,integrable_count_iff.mpr ?_⟩
    exact (Summable.of_nonneg_of_le (fun y => integral_nonneg fun _ => norm_nonneg _)
      (fun y => (hp y).2) (weight_sum hs M x)).norm
  filter_upwards [hi.prod_left_ae] with σ hσ
  exact (integrable_count_iff.mp hσ).of_norm

def remainder (s : ℝ) (E D : Finset Site) (x : Site) (σ : Spin) :=
  ∑' y : {z : Site // z ∉ D}, ‖outside s E σ x y.val‖

lemma remainder_bound (hs : s ∈ Ioo (0:ℝ) 1) (hM : 0 ≤ M)
    (hb : ∀ z, Integrable (fun σ => σ z) π ∧ (∫ σ, ‖σ z‖ ∂π) ≤ M)
    (E D : Finset Site) (x : Site) :
    Integrable (remainder s E D x) π ∧
    (∫ σ, remainder s E D x σ ∂π) ≤ ∑' y : {z : Site // z ∉ D}, weight s M x y.val := by
  let A := (D : Set Site)ᶜ
  let F (y : A) (σ : Spin) := ‖outside s E σ x y.val‖
  have hm (y : A) := (outside_bound hM hb s E x y.val).1.norm
  have hw := (weight_sum hs M x).subtype A
  have hf : Summable (fun y => ∫ σ, F y σ ∂π) :=
    Summable.of_nonneg_of_le (fun y => integral_nonneg fun _ => norm_nonneg _)
      (fun y => (outside_bound hM hb s E x y.val).2) hw
  have hs' : Summable (fun y => ∫ σ, ‖F y σ‖ ∂π) := by simpa only [F,norm_norm] using hf
  constructor
  · have he : Integrable (Function.uncurry F) (Measure.count.prod π) := by
      have hmeas : Measurable (Function.uncurry F) := by
        apply measurable_from_prod_countable_right
        exact fun y => (measurable_outside s E x y.val).norm
      exact (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
        ⟨ae_of_all _ hm,integrable_count_iff.mpr hs'.norm⟩
    refine he.integral_prod_right.congr ?_
    filter_upwards [he.prod_left_ae] with σ hσ
    rw [integral_countable hσ]
    simp only [count_real_singleton,one_smul]
    rfl
  · change (∫ σ, ∑' y, F y σ ∂π) ≤ _
    rw [← integral_tsum_of_summable_integral_norm (F := F) hm hs']
    exact hf.tsum_le_tsum (fun y => (outside_bound hM hb s E x y.val).2) hw

def tail (s M : ℝ) (E D : Finset Site) :=
  ∑ i : E, ∑' y : {z : Site // z ∉ D}, weight s M i.val y.val

lemma tail_zero (s M : ℝ) (E : Finset Site) : Tendsto (tail s M E) atTop (𝓝 0) := by
  unfold tail
  simpa only [Finset.sum_const_zero] using
    tendsto_finsetSum (Finset.univ : Finset E) (fun i _ =>
      tendsto_tsum_compl_atTop_zero (weight s M i.val))

theorem truncate_in_mean (hs : s ∈ Ioo (0:ℝ) 1) (hM : 0 ≤ M)
    (hb : ∀ z, Integrable (fun σ => σ z) π ∧ (∫ σ, ‖σ z‖ ∂π) ≤ M)
    (h : ℝ) (E D : Finset Site) :
    Integrable (fun σ => ‖field s h E σ - truncated s h E D σ‖) π ∧
    (∫ σ, ‖field s h E σ - truncated s h E D σ‖ ∂π) ≤ tail s M E D := by
  let U (σ : Spin) := ∑ i : E, remainder s E D i.val σ
  have hR (i : E) := remainder_bound hs hM hb E D i.val
  have hi : Integrable U π := integrable_finsetSum _ fun i _ => (hR i).1
  have hle : ∀ᵐ σ ∂π, ‖field s h E σ - truncated s h E D σ‖ ≤ U σ := by
    filter_upwards [ae_all_iff.mpr (fun x => summable_outside hs hM hb E x)] with σ hσ
    have hp (i : E) : 0 ≤ remainder s E D i.val σ := tsum_nonneg fun _ => norm_nonneg _
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => hp i)).mpr fun i => ?_
    refine le_trans ?_ (Finset.single_le_sum (f := fun j : E => remainder s E D j.val σ)
      (fun j _ => hp j) (Finset.mem_univ i))
    rw [Pi.sub_apply,field,truncated,add_sub_add_left_eq_sub,
      ← (hσ i.val).sum_add_tsum_subtype_compl D,add_sub_cancel_left]
    exact norm_tsum_le_tsum_norm ((hσ i.val).subtype (fun y => y ∉ D)).norm
  have hj := hi.mono' ((measurable_field s h E).sub
    (continuous_truncated s h E D).measurable).norm.aestronglyMeasurable
      (hle.mono fun σ hσ => by rwa [norm_norm])
  refine ⟨hj,(integral_mono_ae hj hi hle).trans ?_⟩
  unfold U
  rw [integral_finsetSum _ fun i _ => (hR i).1]
  exact Finset.sum_le_sum fun i _ => (hR i).2

end
end ConformalQFT.Lattice.Spec
