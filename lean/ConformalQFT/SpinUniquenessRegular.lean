import ConformalQFT.SpinUniquenessGrowth

/-! A single-site DLR bound and Borel--Cantelli improve the exponent in
the growth envelope twice. No stationarity or moment bound on the state is
required. -/

namespace ConformalQFT.Lattice.Uniqueness
open MeasureTheory Set Filter Topology Griffiths Spec SpinCompact
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1400000

variable {s g m M d C : ℝ} {E : Finset Site} {π : State}

lemma zero_law (s g m : ℝ) (E : Finset Site) :
    (law s g m (0 : Space E)).map (replace E 0) = finiteLaw s g m 0 E := by
  rw [finiteLaw, ← uniform_law]
  rfl

private lemma upper_tail (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g)
    (hc : ExpBound (finiteLaw s g m 0 E) 1 C) (i : E) (r : ℝ)
    (hd : 0 ≤ d) (b : Space E)
    (hb : ∀ j, b j ≤ (2 * A s g m - kinetic s 0) * d + g * d^3) :
    (law s g m b).real {t | d + r < t i} ≤ C / Real.exp r := by
  let B := {t : Space E | d + r < t i}
  have hm : MeasurableSet B := measurableSet_lt measurable_const (measurable_pi_apply _)
  have hmono : Monotone (B.indicator (1 : Space E → ℝ)) := by
    intro x y hxy
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx, indicator_of_mem (show y ∈ B from
        lt_of_lt_of_le hx (hxy i))]
      exact le_rfl
    · rw [indicator_of_notMem hx]
      exact indicator_nonneg (fun _ _ => zero_le_one) _
  have ho := shift_compare (m := m) (c := 0) (b := b) hs hg hd
    (fun j => by simpa using hb j) _ (measurable_one.indicator hm) hmono
    ⟨1,fun t => by by_cases ht : t ∈ B <;> simp [ht]⟩
  rw [integral_indicator_one hm] at ho
  let P := law s g m (0 : Space E)
  have : IsProbabilityMeasure P := probability hs hg m _
  have hF : Integrable (fun t => Real.exp (1 * |t i|)) P ∧
      (∫ t, Real.exp (1 * |t i|) ∂P) ≤ C := by
    have h := hc i.val
    have hme : Measurable (fun σ : Spin => Real.exp (1 * |σ i.val|)) :=
      (measurable_const.mul (measurable_pi_apply i.val).abs).exp
    rw [← zero_law, integrable_map_measure hme.aestronglyMeasurable (replace_measurable E).aemeasurable,
      integral_map (replace_measurable E).aemeasurable hme.aestronglyMeasurable] at h
    simpa only [Function.comp_def,replace,dif_pos i.property] using h
  have he : (fun t : Space E => B.indicator (1 : Space E → ℝ) (t + fun _ => d)) =
      {t : Space E | r < t i}.indicator 1 := by
    funext t
    simp [B,indicator,add_comm (t i)]
  rw [he,integral_indicator_one (measurableSet_lt measurable_const (measurable_pi_apply i))] at ho
  let F (t : Space E) := Real.exp (1 * |t i|)
  have hsub : {t : Space E | r < t i} ⊆ {t | Real.exp r ≤ F t} := fun t ht =>
    Real.exp_le_exp.mpr (by rw [one_mul]; exact (le_of_lt ht).trans (le_abs_self _))
  refine ho.trans ((measureReal_mono hsub).trans ((le_div_iff₀' (Real.exp_pos _)).mpr ?_))
  exact (mul_meas_ge_le_integral_of_nonneg (f := F) (ae_of_all _ fun _ => (Real.exp_pos _).le)
    hF.1 (Real.exp r)).trans hF.2

lemma both_tails (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g)
    (hc : ExpBound (finiteLaw s g m 0 E) 1 C) (i : E) (r : ℝ)
    (hd : 0 ≤ d) (b : Space E)
    (hb : ∀ j, |b j| ≤ (2 * A s g m - kinetic s 0) * d + g * d^3) :
    (law s g m b) {t | d + r < |t i|} ≤ ENNReal.ofReal (2 * C / Real.exp r) := by
  have : IsProbabilityMeasure (law s g m b) := probability hs hg m _
  have ha := upper_tail hs hg hc i r hd b fun j => (le_abs_self _).trans (hb j)
  have hl := upper_tail hs hg hc i r hd (-b) fun j => (neg_le_abs _).trans (hb j)
  have ht : (law s g m (-b)).real {t | d + r < t i} =
      (law s g m b).real {t | d + r < -t i} := by
    rw [← integral_indicator_one (measurableSet_lt measurable_const (measurable_pi_apply i)),
      negate]
    exact integral_indicator_one (s := {t : Space E | d + r < -t i})
      (measurableSet_lt measurable_const (measurable_pi_apply i).neg)
  rw [ht] at hl
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  have he : {t : Space E | d + r < |t i|} =
      {t | d + r < t i} ∪ {t | d + r < -t i} := by ext; simp [abs_eq_max_neg]
  rw [he]
  exact (measureReal_union_le _ _).trans ((add_le_add ha hl).trans_eq (by ring))

lemma field_replace (s : ℝ) (E : Finset Site) (σ : Spin) (t : Space E) :
    field s 0 E (replace E σ t) = field s 0 E σ := by
  funext i
  unfold field
  congr 1
  refine tsum_congr fun y => ?_
  by_cases hy : y ∈ E <;> simp [outside,replace,hy]

private def excess (s K D r : ℝ) (x : Site) : Set Spin :=
  {σ | (∀ j, |field s 0 {x} σ j| ≤ K) ∧ D + r < |σ x|}

private lemma excess_bound (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hp : Gibbs s g m π)
    (x : Site) (r K : ℝ) (hd : 0 ≤ d)
    (hc : ExpBound (finiteLaw s g m 0 {x}) 1 C)
    (hle : K ≤ (2 * A s g m - kinetic s 0) * d + g * d^3) :
    π (excess s K d r x) ≤ ENNReal.ofReal (2 * C / Real.exp r) := by
  have := hp.1
  let E : Finset Site := {x}
  let i : E := ⟨x,by simp [E]⟩
  have hm : MeasurableSet (excess s K d r x) := by
    change MeasurableSet ({σ | ∀ j, |field s 0 {x} σ j| ≤ K} ∩ {σ : Spin | d + r < |σ x|})
    refine MeasurableSet.inter ?_ (measurableSet_lt measurable_const (measurable_pi_apply x).abs)
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le
      ((measurable_pi_apply j).comp (measurable_field _ _ _)).abs measurable_const
  rw [((hp.2.2 E).2 _ hm).2]
  refine le_trans (b := ∫⁻ _ : Spin, ENNReal.ofReal (2 * C / Real.exp r) ∂π)
    (lintegral_mono fun σ => ?_) (by simp)
  rw [as_law]
  by_cases hb : ∀ j, |field s 0 E σ j| ≤ K
  · refine (measure_mono ?_).trans (both_tails hs hg hc i r hd (field s 0 E σ)
      fun j => (hb j).trans hle)
    intro t ht
    change d + r < |t i|
    have hx : x ∈ E := i.property
    simpa only [replace,dif_pos hx] using ht.2
  · have he : replace E σ ⁻¹' excess s K d r x = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun t ht => hb ?_
      rw [← field_replace s E σ t]
      exact ht.1
    rw [he,measure_empty]
    exact zero_le

lemma summable_exp_decay {p : ℝ} (hp : 3/8 ≤ p) (C : ℝ) (hC : 0 ≤ C) :
    Summable (fun x => C / Real.exp (w p x)) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun x => ?_)
    (summable_inv_fifth.mul_left (C * (16 : ℕ).factorial))
  have hw : (1 + (distance x : ℝ))^5 ≤ w p x ^ 16 := by
    unfold w
    rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (by positivity))
      (by norm_num; linarith)
  have ht := (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp _ (w_pos p x).le 16)
  rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left (hw.trans ht) hC).trans_eq (by ring)

lemma improve (hs : s ∈ Ioo (3/4:ℝ) 1) (hg : 0 < g) (hp : Gibbs s g m π)
    {p : ℝ} (hl : 3/8 ≤ p) (hu : p ≤ 3/4) (h : ∀ᵐ σ ∂π, Growth (2*p) σ) :
    ∀ᵐ σ ∂π, Growth p σ := by
  have h0 : 0 ≤ p := by linarith
  obtain ⟨M,hM,hth⟩ := shift_threshold s hg m
  obtain ⟨C,hC,hc⟩ := SpinStates.finite_exp (basic_range hs) hg m le_rfl 1
  let d (n : ℕ) (x : Site) := (M+n) * w p x
  let B (n : ℕ) (x : Site) := excess s (n * w (2*p) x) (d n x) (w p x) x
  have hfin (n : ℕ) : ∑' x, π (B n x) ≠ ∞ := by
    refine ne_top_of_le_ne_top (summable_exp_decay hl (2*C) (by positivity)).tsum_ofReal_ne_top
      (ENNReal.tsum_le_tsum fun x => ?_)
    have hm : 0 ≤ M := zero_le_one.trans hM
    have hd : M ≤ d n x := (le_add_of_nonneg_right (Nat.cast_nonneg n)).trans
      (le_mul_of_one_le_right (by positivity) (w_one h0 x))
    refine excess_bound (basic_range hs) hg hp x (w p x) _ (hm.trans hd) (hc _) ?_
    refine le_trans ?_ (hth _ hd)
    rw [show d n x = (M+n) * w p x from rfl, mul_pow, w_sq]
    exact mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (w_pos _ _).le
  filter_upwards [h, ae_all_iff.mpr (fun n => ae_finite_setOfPred_mem (hfin n))] with σ hσ hB
  obtain ⟨n,hn⟩ := field_growth hs (p := 2*p) ⟨by linarith,by linarith⟩ hσ
  obtain ⟨R,hR⟩ := ((hB n).image (fun x => |σ x|)).bddAbove
  refine ⟨max (M+n+1) R, le_max_of_le_left (by linarith [Nat.cast_nonneg (α := ℝ) n]), fun x => ?_⟩
  by_cases hx : σ ∈ B n x
  · exact (hR (mem_image_of_mem _ hx)).trans ((le_max_right _ _).trans
      (le_mul_of_one_le_right (le_max_of_le_left (by linarith [Nat.cast_nonneg (α := ℝ) n]))
        (w_one h0 x)))
  · have ht : |σ x| ≤ d n x + w p x := le_of_not_gt fun ht => hx ⟨fun j => by
      simpa only [Finset.mem_singleton.mp j.property] using hn {x} j,ht⟩
    refine ht.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (w_pos _ _).le))
    unfold d
    ring_nf
    exact le_rfl

theorem regular (hs : s ∈ Ioo (3/4:ℝ) 1) (hg : 0 < g) (hp : Gibbs s g m π) :
    ∀ᵐ σ ∂π, Growth (3/8) σ := by
  refine improve hs hg hp le_rfl (by norm_num) ?_
  rw [show (2:ℝ)*(3/8) = 3/4 by norm_num]
  refine improve hs hg hp (by norm_num) le_rfl ?_
  rw [show (2:ℝ)*(3/4) = 3/2 by norm_num]
  exact hp.2.1.2.mono fun _ h => growth_tempered h

end
end ConformalQFT.Lattice.Uniqueness
