import ConformalQFT.SpinUniquenessLower

/-! Every Gibbs law has asymptotically no lower tail below the free
second moment. With stationarity this compares the single-site square
expectations, and in the free state it gives concentration. -/

namespace ConformalQFT.Lattice.Uniqueness
open MeasureTheory Set Filter Topology Griffiths Spec SpinCompact SpinStates SpinTemper SpinConditional
open scoped BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1700000
variable {s g m r c : ℝ} {π ρ : State} {E : Finset Site}

def average (n : ℕ) (σ : Spin) := squares (fun i : cube n => i.val) σ / (cube n).card

lemma average_nn (n : ℕ) (σ : Spin) : 0 ≤ average n σ :=
  div_nonneg (squares_nn _ _) (cube_pos _).le

lemma average_cont (n : ℕ) : Continuous (average n) :=
  (squares_cont _).div_const _

lemma avg_int (hi : AllInt π) (n : ℕ) : Integrable (average n) π :=
  (hi.block _).div_const _

lemma average_stationary (hi : AllInt π) (ht : ∀ a, MeasurePreserving (shift a) π π)
    (n : ℕ) : (∫ σ, average n σ ∂π) = localSq π := by
  have : Nonempty ↥(cube n) := ⟨⟨0,cube_origin _⟩⟩
  have hh := stationary_first hi ht (fun i : cube n => i.val)
  rw [first,Fintype.card_coe] at hh
  unfold average
  rw [integral_div]
  exact hh

def lowerPart (c : ℝ) (n : ℕ) : Spin →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun σ => max (c - average n σ) 0)
    ((continuous_const.sub (average_cont _)).max continuous_const) |c| (fun σ => by
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le ((sub_le_self _ (average_nn _ _)).trans (le_abs_self _)) (abs_nonneg _))

lemma laplace_tail (hs : s ∈ Ioo (3/4:ℝ) 1) (hg : 0 < g) (hp : Free s g m π)
    (hc : c < localSq π) :
    ∃ r > (0:ℝ), ∀ σ : Spin, Growth (3/8) σ → ∀ᶠ n in atTop,
      (∫ t, Real.exp (r * ((cube n).card * c - sqTotal t))
        ∂specification s g m 0 (cube n) σ) ≤ 1 := by
  obtain ⟨d,hd,hd'⟩ := exists_between hc
  have hs' := basic_range hs
  obtain ⟨r,hr,ht⟩ := larger_mass hs' hg hp hd'
  refine ⟨r,hr,fun σ hσ => ?_⟩
  filter_upwards [ht,surface_log hs hg (m+r) hσ (mul_pos hr (sub_pos.mpr hd))] with n hn hlog
  let E := cube n
  let b := field s 0 E σ
  have hu := mass_tangent hs' hg m r E
  have hz := field_log hs' hg m b
  have he (t : Space E) : Real.exp (r * (E.card * c - sqTotal t)) =
      Real.exp (r * E.card * (c - variance s)) *
        Real.exp (r * (E.card * variance s - sqTotal t)) := by rw [← Real.exp_add]; ring_nf
  rw [as_law]
  change (∫ t, Real.exp (r * (E.card * c - sqTotal t)) ∂law s g m b) ≤ _
  simp_rw [he]
  rw [integral_const_mul,ratio_one hs' hg,← Real.log_le_log_iff
    (mul_pos (Real.exp_pos _) (div_pos (Z_pos hs' hg _ _) (Z_pos hs' hg _ _))) one_pos,
    Real.log_mul (Real.exp_pos _).ne' (div_pos (Z_pos hs' hg _ _) (Z_pos hs' hg _ _)).ne',
    Real.log_exp,Real.log_div (Z_pos hs' hg _ _).ne' (Z_pos hs' hg _ _).ne',Real.log_one]
  unfold b E at *
  linarith only [hu,hz,hlog,mul_le_mul_of_nonneg_left hn hr.le]

lemma lower_bound (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hr : 0 < r) (σ : Spin) (n : ℕ)
    (hb : (∫ t, Real.exp (r * ((cube n).card * c - sqTotal t))
        ∂specification s g m 0 (cube n) σ) ≤ 1) :
    update s g m 0 (cube n) (lowerPart c n) σ ≤ 1 / (r * (cube n).card) := by
  let E := cube n
  let P := specification s g m 0 E σ
  let f (t : Space E) := Real.exp (r * (E.card * c - sqTotal t))
  have hp : IsProbabilityMeasure P := specification_probability hs hg m 0 E σ
  have hi : Integrable f P := by
    refine Integrable.of_bound (show Continuous f by unfold f sqTotal; fun_prop).aestronglyMeasurable
      (Real.exp (r * (E.card * c))) (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ f t from (Real.exp_pos _).le)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_self _ (sqTotal_nn t)) hr.le)
  have hn : 0 < (E.card:ℝ) := cube_pos _
  have hF : Integrable (fun t => lowerPart c n (replace E σ t)) P :=
    Integrable.of_bound ((lowerPart c n).continuous.comp (replace_right _ _)).aestronglyMeasurable
      ‖lowerPart c n‖ (ae_of_all _ fun _ => (lowerPart c n).norm_coe_le_norm _)
  refine (integral_mono hF (hi.div_const (r*E.card)) (fun t => ?_)).trans ?_
  · have he : squares (fun i : E => i.val) (replace E σ t) = sqTotal t :=
      Finset.sum_congr rfl fun i _ => by rw [replace,dif_pos i.property]
    change max (c - squares (fun i : E => i.val) (replace E σ t) / E.card) 0 ≤ f t / _
    rw [he]
    refine max_le ((le_div_iff₀ (by positivity)).mpr ?_) (div_nonneg (Real.exp_pos _).le (by positivity))
    rw [show (c - sqTotal t / E.card) * (r * E.card) = r * (E.card * c - sqTotal t) by
      field_simp]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  rw [integral_div]
  exact div_le_div_of_nonneg_right hb (by positivity)

theorem lower_vanish (hs : s ∈ Ioo (3/4:ℝ) 1) (hg : 0 < g)
    (hp : Free s g m π) (hρ : Gibbs s g m ρ) (hc : c < localSq π) :
    Tendsto (fun n => ∫ σ, lowerPart c n σ ∂ρ) atTop (𝓝 0) := by
  have := hρ.1
  obtain ⟨r,hr,ht⟩ := laplace_tail hs hg hp hc
  let F (n : ℕ) := update s g m 0 (cube n) (lowerPart c n)
  have hl : Tendsto (fun n => ∫ σ, F n σ ∂ρ) atTop (𝓝 (∫ _ : Spin, (0:ℝ) ∂ρ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => |c|)
      (fun n => (specification_measurable s g m 0 (cube n) (lowerPart c n)).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun σ => ?_) ?_
    · have hp := specification_probability (basic_range hs) hg m 0 (cube n) σ
      refine (norm_integral_le_of_norm_le_const (C := |c|) (ae_of_all _ fun t => ?_)).trans
        (by simp)
      change ‖max (c - average n (replace (cube n) σ t)) 0‖ ≤ _
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le ((sub_le_self _ (average_nn _ _)).trans (le_abs_self _)) (abs_nonneg _)
    filter_upwards [regular hs hg hρ] with σ hσ
    refine squeeze_zero' (Eventually.of_forall fun n =>
      integral_nonneg fun _ => le_max_right _ _) ?_
      (show Tendsto (fun n => 1 / (r * (cube n).card)) atTop (𝓝 0) from
        tendsto_const_nhds.div_atTop (cube_top.const_mul_atTop hr))
    exact (ht σ hσ).mono fun n hn => lower_bound (basic_range hs) hg hr σ n hn
  rw [integral_zero] at hl
  exact hl.congr fun n => dlr_integral (basic_range hs) hg hρ _ _

theorem free_minimum (hs : s ∈ Ioo (3/4:ℝ) 1) (hg : 0 < g)
    (hp : Free s g m π) (hρ : Gibbs s g m ρ)
    (ht : ∀ a, MeasurePreserving (shift a) ρ ρ) (hi : AllInt ρ) :
    localSq π ≤ localSq ρ := by
  have := hρ.1
  by_contra! h
  obtain ⟨c,hc,hc'⟩ := exists_between h
  obtain ⟨n,hn⟩ := ((lower_vanish hs hg hp hρ hc').eventually_lt_const (sub_pos.mpr hc)).exists
  have hl := integral_mono ((integrable_const c).sub (avg_int hi n))
    ((lowerPart c n).integrable ρ) (fun σ => le_max_left _ _)
  rw [integral_sub' (integrable_const _) (avg_int hi n),integral_const,probReal_univ,one_smul,
    average_stationary hi ht] at hl
  exact hn.not_ge hl

end
end ConformalQFT.Lattice.Uniqueness
