import ConformalQFT.SpinUniquenessRegular
import Mathlib.Analysis.Convex.Integral

/-! Bounding a finite-volume average with arbitrary nonnegative sources by
the infinite-volume magnetization in a uniform field and a boundary cost. -/

namespace ConformalQFT.Lattice.Uniqueness
open MeasureTheory Set Filter Topology Griffiths Spec
noncomputable section
set_option maxHeartbeats 1200000
variable {s g m h : ℝ} {E : Finset Site} {b c : Space E} {π : State}

def mean (s g m : ℝ) (b : Space E) (i : E) := ∫ t, t i ∂law s g m b

lemma neg_mean (s g m : ℝ) (b : Space E) (i : E) :
    mean s g m (-b) i = - mean s g m b i := by
  rw [mean, negate]
  simp only [Pi.neg_apply, integral_neg, mean]

lemma zero_mean (s g m : ℝ) (i : E) : mean s g m 0 i = 0 := by
  have h := neg_mean s g m 0 i
  rw [neg_zero] at h
  linarith

private def cut (n : ℕ) (x : ℝ) := max (-(n:ℝ)) (min x (n:ℝ))

private lemma cut_limit {P : Measure (Space E)} {f : Space E → ℝ} (hi : Integrable f P) :
    Tendsto (fun n => ∫ t, cut n (f t) ∂P) atTop (𝓝 (∫ t, f t ∂P)) := by
  refine tendsto_integral_of_dominated_convergence (fun t => ‖f t‖)
    (fun n => (show Continuous (cut n) by unfold cut; fun_prop).comp_aestronglyMeasurable hi.1)
    hi.norm (fun n => ae_of_all _ fun t => ?_) (ae_of_all _ fun t => ?_)
  · rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_le]
    have hn := Nat.cast_nonneg (α := ℝ) n
    exact ⟨le_max_of_le_right (le_min (neg_abs_le _) ((neg_nonpos.mpr (abs_nonneg _)).trans hn)),
      max_le ((neg_nonpos.mpr hn).trans (abs_nonneg _)) ((min_le_left _ _).trans (le_abs_self _))⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |f t|] with n hn
    rw [cut,min_eq_left (abs_le.mp hn).2,max_eq_right (abs_le.mp hn).1]

lemma compare_integral (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) {d : ℝ} (hd : 0 ≤ d)
    (hle : ∀ i, b i ≤ c i + (2 * A s g m - kinetic s 0) * d + g * d^3)
    {f : Space E → ℝ} (hf : Measurable f) (hm : Monotone f) (hi : Integrable f (law s g m b))
    (hj : Integrable (fun t => f (t + fun _ => d)) (law s g m c)) :
    (∫ t, f t ∂law s g m b) ≤ ∫ t, f (t + fun _ => d) ∂law s g m c := by
  refine le_of_tendsto_of_tendsto (cut_limit hi) (cut_limit hj) (Eventually.of_forall fun n =>
    shift_compare hs hg hd hle (fun t => cut n (f t))
      ((show Continuous (cut n) by unfold cut; fun_prop).measurable.comp hf)
      (fun _ _ hxy => max_le_max le_rfl (min_le_min (hm hxy) le_rfl)) ⟨n,fun t => ?_⟩)
  exact abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self (Nat.cast_nonneg _)) (min_le_right _ _)⟩

lemma compare_int (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (h : b ≤ c)
    {f : Space E → ℝ} (hf : Measurable f) (hm : Monotone f)
    (hi : Integrable f (law s g m b)) (hj : Integrable f (law s g m c)) :
    (∫ t, f t ∂law s g m b) ≤ ∫ t, f t ∂law s g m c := by
  have he : (fun _ : E => (0:ℝ)) = 0 := rfl
  simpa only [he,add_zero] using compare_integral (c := c) hs hg (le_refl 0)
    (fun i => by simpa using h i) hf hm hi (by simpa only [he,add_zero] using hj)

lemma mean_mono (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m : ℝ) (h : b ≤ c) (i : E) :
    mean s g m b i ≤ mean s g m c i :=
  compare_int hs hg h (measurable_pi_apply i) (fun _ _ hxy => hxy i)
    (coord_int hs hg m b i) (coord_int hs hg m c i)

lemma mean_nn (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m : ℝ) (h : 0 ≤ b) (i : E) :
    0 ≤ mean s g m b i := (zero_mean s g m i).ge.trans (mean_mono hs hg m h i)

lemma mean_bound (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ i, b i ≤ (2 * A s g m - kinetic s 0) * D + g * D^3) (i : E) :
    mean s g m b i ≤ D := by
  have := probability hs hg m (0 : Space E)
  have ht := compare_integral (c := 0) hs hg hd (fun j => by simpa using h j)
    (measurable_pi_apply i) (fun _ _ hxy => hxy i) (coord_int hs hg m b i)
    ((coord_int hs hg m 0 i).add (integrable_const D))
  change mean s g m b i ≤ ∫ t, t i + D ∂law s g m (0 : Space E) at ht
  rw [integral_add (coord_int hs hg m _ i) (integrable_const _),
    integral_const,probReal_univ,one_smul,← mean,zero_mean,zero_add] at ht
  exact ht

/-- The supporting hyperplane for the logarithm of the partition function.
This argument needs integrability at the two endpoints only. -/
lemma tangent (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m : ℝ) (b c : Space E) :
    (∑ i, (c i - b i) * mean s g m b i) ≤ Real.log (Z s g m c) - Real.log (Z s g m b) := by
  let F (t : Space E) := ∑ i, (c i - b i) * t i
  have := probability hs hg m b
  have hi (i : E) := (coord_int hs hg m b i).const_mul (c i - b i)
  have hF : Integrable F (law s g m b) := integrable_finsetSum _ fun i _ => hi i
  have he (t : Space E) : Real.exp (exponent s g m b t) * Real.exp (F t) =
      Real.exp (exponent s g m c t) := by
    unfold F
    rw [← Real.exp_add,exponent,exponent,add_assoc,← Finset.sum_add_distrib]
    congr 2
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hj : Integrable (Real.exp ∘ F) (law s g m b) := by
    rw [law, integrable_tilted_iff (density_int hs hg m b)]
    simp only [Function.comp_apply,smul_eq_mul,he]
    exact density_int hs hg m c
  have ht := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ => mem_univ _) hF hj
  rw [expect s g m b (fun t => Real.exp (F t))] at ht
  simp_rw [he] at ht
  rw [← Real.log_div (Z_pos hs hg m c).ne' (Z_pos hs hg m b).ne',
    Real.le_log_iff_exp_le (div_pos (Z_pos hs hg m c) (Z_pos hs hg m b))]
  unfold F at ht
  rw [integral_finsetSum _ fun i _ => hi i] at ht
  simp_rw [integral_const_mul] at ht
  exact ht

lemma pressure (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m : ℝ) (h : ℝ) (b : Space E) :
    h * (∑ i, mean s g m b i) ≤ h * (∑ i : E, mean s g m (fun _ => h) i) +
      ∑ i, b i * mean s g m b i := by
  have h1 := tangent hs hg m b (fun _ => h)
  have h2 := tangent hs hg m (fun _ : E => h) 0
  have h3 := tangent hs hg m 0 b
  simp only [Pi.zero_apply,sub_mul,zero_mean,mul_zero,zero_sub,
    Finset.sum_sub_distrib,Finset.sum_const_zero,← Finset.mul_sum] at h1 h2 h3
  linarith

lemma mean_le_volume (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hh : 0 ≤ h)
    (hp : StateLimit (fun r => finiteLaw s g m h (cube r)) atTop π) (i : E) :
    mean s g m (fun _ => h) i ≤ ∫ σ, σ 0 ∂π := by
  have ht := SpinStates.volume_moment hs hg hh hp (fun _ : Fin 1 => i.val)
  simp only [Fin.prod_univ_one] at ht
  have ha := volume_stationary hs hg hh hp i.val
  have he := integral_map (μ := π) ha.measurable.aemeasurable
    (f := fun σ : Spin => σ 0) (measurable_pi_apply _).aestronglyMeasurable
  rw [ha.map_eq] at he
  simp only [zero_add] at he
  rw [he]
  refine ge_of_tendsto ht ?_
  filter_upwards [SpinStates.eventually_subset E] with r hr
  have hl := finite_mono hs hg hh le_rfl hr 1 (fun _ => i.val) (m := m)
  simp only [Fin.prod_univ_one] at hl
  rw [mean,uniform_law]
  refine le_trans (le_of_eq ?_) hl
  rw [finiteLaw,integral_map (replace_measurable E).aemeasurable
    (measurable_pi_apply _).aestronglyMeasurable]
  simp only [replace,dif_pos i.property]

lemma total_mean (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hh : 0 < h)
    (hp : StateLimit (fun r => finiteLaw s g m h (cube r)) atTop π)
    (hb : 0 ≤ b) {D : ℝ} (hd : 0 ≤ D)
    (hD : ∀ i, b i ≤ (2 * A s g m - kinetic s 0) * D + g * D^3) :
    h * (∑ i, mean s g m b i) ≤ h * (E.card * ∫ σ, σ 0 ∂π) + D * (∑ i, b i) := by
  refine (pressure hs hg m h b).trans (add_le_add (mul_le_mul_of_nonneg_left ?_ hh.le) ?_)
  · simpa using Finset.sum_le_sum (s := Finset.univ) fun (i : E) _ => mean_le_volume hs hg hh.le hp i
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    (mul_le_mul_of_nonneg_left (mean_bound hs hg hd hD i) (hb i)).trans_eq (mul_comm _ _)

end
end ConformalQFT.Lattice.Uniqueness
