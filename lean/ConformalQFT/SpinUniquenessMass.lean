import ConformalQFT.SpinUniquenessBulk
import ConformalQFT.SpinUniquenessSymmetry

/-! A positive mass increment and the lower tail of the square average.
The additive renormalization constant cancels between the two endpoints
of the partition function ratio. -/

namespace ConformalQFT.Lattice.Uniqueness
open MeasureTheory Set Filter Topology Griffiths Spec SpinCompact
noncomputable section
set_option maxHeartbeats 1400000

variable {s g m r : ℝ} {E : Finset Site} {π : State}

def sqTotal (t : Space E) := ∑ i, t i ^ 2

lemma sqTotal_nn (t : Space E) : 0 ≤ sqTotal t := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sqTotal_cont (E : Finset Site) : Continuous (sqTotal (E := E)) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).pow _

lemma sqTotal_int (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m : ℝ) (E : Finset Site) :
    Integrable sqTotal (law s g m (0 : Space E)) := by
  rw [show (0 : Space E) = (fun _ => 0) from rfl,uniform_law]
  have hi := (Tangle.block_int hs hg m 0 E (fun i : E => i.val)).1
  have he (t : Space E) : squares (fun i : E => i.val) (replace E 0 t) = sqTotal t :=
    Finset.sum_congr rfl fun i _ => by rw [replace,dif_pos i.property]
  simp_rw [he] at hi
  exact hi

lemma mass_exponent (s g m r : ℝ) (b t : Space E) :
    exponent s g (m+r) b t = exponent s g m b t +
      r * ((E.card:ℝ) * variance s - sqTotal t) := by
  have he : (E.card:ℝ) * variance s = ∑ _ : E, variance s := by simp
  rw [he,exponent,exponent,logW,logW,sqTotal,← Finset.sum_sub_distrib,Finset.mul_sum,
    add_right_comm]
  congr 1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by unfold single A B; ring

lemma ratio (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m r : ℝ) (b : Space E)
    (F : Space E → ℝ) :
    (∫ t, Real.exp (r * ((E.card:ℝ)*variance s - sqTotal t)) * F t ∂law s g m b) =
      (Z s g (m+r) b / Z s g m b) * ∫ t, F t ∂law s g (m+r) b := by
  rw [expect,expect]
  simp_rw [← mul_assoc (Real.exp (exponent _ _ _ _ _)),← Real.exp_add,← mass_exponent]
  have hp := Z_pos hs hg m b
  have hp' := Z_pos hs hg (m+r) b
  field_simp

lemma ratio_one (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m r : ℝ) (b : Space E) :
    (∫ t, Real.exp (r * ((E.card:ℝ)*variance s - sqTotal t)) ∂law s g m b) =
      Z s g (m+r) b / Z s g m b := by
  have := probability hs hg (m+r) b
  simpa using ratio hs hg m r b (fun _ => 1)

lemma exp_mass_int (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m r : ℝ) (b : Space E) :
    Integrable (fun t => Real.exp (r * ((E.card:ℝ)*variance s - sqTotal t))) (law s g m b) := by
  rw [law,integrable_tilted_iff (density_int hs hg m b)]
  simp only [smul_eq_mul,← Real.exp_add,← mass_exponent]
  exact density_int hs hg (m+r) b

lemma mass_tangent (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m r : ℝ) (E : Finset Site) :
    Real.log (Z s g (m+r) (0 : Space E)) - Real.log (Z s g m (0 : Space E)) ≤
      r * ((E.card:ℝ)*variance s - ∫ t, sqTotal t ∂law s g (m+r) (0 : Space E)) := by
  have := probability hs hg (m+r) (0 : Space E)
  have hi := sqTotal_int hs hg (m+r) E
  let P := law s g (m+r) (0 : Space E)
  let F (t : Space E) := -r * ((E.card:ℝ)*variance s - sqTotal t)
  have hF : Integrable F P := ((integrable_const _).sub hi).const_mul _
  have he := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all P fun _ => mem_univ _) hF (exp_mass_int hs hg (m+r) (-r) 0)
  unfold F P at he
  rw [ratio_one hs hg,add_neg_cancel_right,integral_const_mul,
    integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul] at he
  have h := Real.log_le_log (Real.exp_pos _) he
  rw [Real.log_exp, Real.log_div (Z_pos hs hg m _).ne' (Z_pos hs hg (m+r) _).ne'] at h
  linarith only [h]

lemma zero_origin_int (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m : ℝ) (E : Finset Site)
    (he : (0:Site) ∈ E) :
    Integrable (fun t => t ⟨0,he⟩ ^ 2) (law s g m (0 : Space E)) ∧
    (∫ t, t ⟨0,he⟩ ^ 2 ∂law s g m (0 : Space E)) = localSq (finiteLaw s g m 0 E) := by
  have hi := (finite_all hs hg m 0 E).power 0 2
  have hc : Continuous (fun σ : Spin => σ 0 ^ 2) := (continuous_apply _).pow 2
  rw [← zero_law,integrable_map_measure hc.aestronglyMeasurable (replace_measurable _).aemeasurable] at hi
  rw [localSq,← zero_law,integral_map (replace_measurable _).aemeasurable hc.aestronglyMeasurable]
  simpa only [Function.comp_def, replace,dif_pos he,and_true] using hi

lemma mass_right (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m : ℝ) (E : Finset Site)
    (he : (0:Site) ∈ E) :
    Tendsto (fun r => localSq (finiteLaw s g (m+r) 0 E)) (𝓝[>] (0:ℝ))
      (𝓝 (localSq (finiteLaw s g m 0 E))) := by
  let P := law s g m (0 : Space E)
  let F (r : ℝ) (t : Space E) := Real.exp (r * ((E.card:ℝ)*variance s - sqTotal t))
  have := probability hs hg m (0 : Space E)
  have ht (G : Space E → ℝ) (hi : Integrable G P) :
      Tendsto (fun r => ∫ t, F r t * G t ∂P) (𝓝[>] (0:ℝ)) (𝓝 (∫ t, G t ∂P)) := by
    let C := Real.exp |(E.card:ℝ)*variance s|
    refine tendsto_integral_filter_of_dominated_convergence (fun t => C * ‖G t‖)
      (Eventually.of_forall fun r =>
        (((continuous_const.mul (continuous_const.sub (sqTotal_cont E))).rexp :
          Continuous (F r)).aestronglyMeasurable.mul hi.1))
      ?_ (hi.norm.const_mul _) (ae_of_all _ fun t => ?_)
    · filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 from one_pos)] with r hr
      refine ae_of_all _ fun t => ?_
      rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ F r t from (Real.exp_pos _).le)]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      exact (mul_le_mul_of_nonneg_left ((sub_le_self _ (sqTotal_nn t)).trans (le_abs_self _))
        hr.1.le).trans (mul_le_of_le_one_left (abs_nonneg _) hr.2)
    · have hc : Continuous (fun r : ℝ => F r t * G t) := by unfold F; fun_prop
      simpa only [F,zero_mul,Real.exp_zero,one_mul] using hc.continuousWithinAt
        (x := 0) (s := Ioi 0) |>.tendsto
  obtain ⟨hi,hf⟩ := zero_origin_int hs hg m E he
  have h1 := ht _ hi
  have h2 := ht _ (integrable_const (1:ℝ))
  simp only [integral_const,probReal_univ,one_smul,mul_one] at h2
  have hl := h1.div h2 one_ne_zero
  unfold P F at hl
  rw [div_one,hf] at hl
  refine hl.congr' (Eventually.of_forall fun r => ?_)
  simp only [Pi.div_apply]
  rw [ratio_one hs hg,ratio hs hg,(zero_origin_int hs hg (m+r) E he).2,
    mul_div_cancel_left₀ _ (div_pos (Z_pos hs hg _ _) (Z_pos hs hg _ _)).ne']

end
end ConformalQFT.Lattice.Uniqueness
