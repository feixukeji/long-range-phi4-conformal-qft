import ConformalQFT.Griffiths

/-! Passing signed moments through weak convergence with an eventual uniform
second moment bound. Eventual hypotheses allow the one-sided field limit. -/

namespace ConformalQFT.Lattice

open MeasureTheory Set Filter Topology
open scoped BoundedContinuousFunction ENNReal

noncomputable section

def SecondBound (F : Spin → ℝ) (C : ℝ) (P : State) : Prop :=
  IsProbabilityMeasure P ∧ Integrable (fun σ => (F σ)^2) P ∧ (∫ σ, (F σ)^2 ∂P) ≤ C

namespace SecondBound

variable {F : Spin → ℝ} {C : ℝ} {P : State}
  {ι : Type} {l : Filter ι} [l.NeBot] {μ : ι → State}

lemma integrable (hb : SecondBound F C P) (hc : Continuous F) : Integrable F P := by
  have := hb.1
  refine ((integrable_const (1:ℝ)).add hb.2.1).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun σ => ?_)
  change ‖F σ‖ ≤ 1 + (F σ)^2
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [sq_nonneg (F σ - 1), sq_nonneg (F σ + 1)]

private def cutSquare (hc : Continuous F) (n : ℕ) : Spin →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun σ => min ((F σ)^2) (n:ℝ))
    ((hc.pow 2).min continuous_const) n fun σ => by
      rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg n))]
      exact min_le_right _ _

lemma of_limit (hw : StateLimit μ l P) (hc : Continuous F)
    (hb : ∀ᶠ i in l, SecondBound F C (μ i)) : SecondBound F C P := by
  have := hw.1
  let f := cutSquare hc
  have hp (n : ℕ) (σ : Spin) : 0 ≤ f n σ := le_min (sq_nonneg _) (Nat.cast_nonneg n)
  have hcap (n : ℕ) : (∫ σ, f n σ ∂P) ≤ C := by
    apply le_of_tendsto (hw.2 (f n))
    filter_upwards [hb] with i hi
    have := hi.1
    exact (integral_mono ((f n).integrable _) hi.2.1 (fun _ => min_le_left _ _)).trans hi.2.2
  have he (σ : Spin) : ENNReal.ofReal ((F σ)^2) = ⨆ n, ENNReal.ofReal (f n σ) := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((F σ)^2)
    exact le_antisymm (le_iSup_of_le n (ENNReal.ofReal_le_ofReal (le_min le_rfl hn.le)))
      (iSup_le fun _ => ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have hl : (∫⁻ σ, ENNReal.ofReal ((F σ)^2) ∂P) ≤ ENNReal.ofReal C := by
    simp_rw [he]
    rw [lintegral_iSup (fun n => (f n).continuous.measurable.ennreal_ofReal)
      (fun _ _ h σ => ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr h)))]
    refine iSup_le fun n => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal ((f n).integrable P) (ae_of_all _ (hp n))]
    exact ENNReal.ofReal_le_ofReal (hcap n)
  have hnn : 0 ≤ᵐ[P] (fun σ => (F σ)^2) := ae_of_all _ fun σ => sq_nonneg _
  have hi : Integrable (fun σ => (F σ)^2) P :=
    ⟨(hc.pow 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnn).mpr (hl.trans_lt ENNReal.ofReal_lt_top)⟩
  have hC := (integral_nonneg (μ := P) (hp 0)).trans (hcap 0)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn] at hl
  exact ⟨hw.1, hi, (ENNReal.ofReal_le_ofReal_iff hC).mp hl⟩

private def cut (hc : Continuous F) (n : ℕ) : Spin →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun σ => max (-(n:ℝ)) (min (F σ) n))
    (continuous_const.max (hc.min continuous_const)) n fun σ => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (neg_le_self (Nat.cast_nonneg n)) (min_le_right _ _)⟩

private lemma cut_error (hb : SecondBound F C P) (hc : Continuous F) {n : ℕ} (hn : 0 < n) :
    dist (∫ σ, F σ ∂P) (∫ σ, cut hc n σ ∂P) ≤ C/n := by
  have := hb.1
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hi := hb.integrable hc
  have hj := (cut hc n).integrable P
  rw [dist_eq_norm, ← integral_sub hi hj]
  refine (norm_integral_le_integral_norm _).trans (le_trans ?_ (div_le_div_of_nonneg_right hb.2.2 hn'.le))
  rw [← integral_div]
  refine integral_mono (hi.sub hj).norm (hb.2.1.div_const _) fun σ => ?_
  change ‖F σ - max (-(n:ℝ)) (min (F σ) n)‖ ≤ (F σ)^2 / n
  rw [Real.norm_eq_abs, le_div_iff₀ hn']
  rcases le_total (F σ) (n:ℝ) with h | h
  · rw [min_eq_left h]
    rcases le_total (F σ) (-(n:ℝ)) with h' | h'
    · rw [max_eq_left h', abs_of_nonpos (sub_nonpos.mpr h')]
      nlinarith [sq_nonneg (F σ + n)]
    · rw [max_eq_right h', sub_self, abs_zero, zero_mul]
      exact sq_nonneg _
  · rw [min_eq_right h, max_eq_right (neg_le_self hn'.le), abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith [sq_nonneg (F σ - n)]

lemma tendsto (hw : StateLimit μ l P) (hc : Continuous F)
    (hb : ∀ᶠ i in l, SecondBound F C (μ i)) :
    Tendsto (fun i => ∫ σ, F σ ∂μ i) l (𝓝 (∫ σ, F σ ∂P)) := by
  have hp := of_limit hw hc hb
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  have h₃ : 0 < δ/3 := by positivity
  obtain ⟨n, hn, hN⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((tendsto_const_div_atTop_nhds_zero_nat C).eventually_lt_const h₃)).exists
  have ht := Metric.tendsto_nhds.mp (hw.2 (cut hc n)) (δ/3) h₃
  filter_upwards [hb, ht] with i hi hi'
  exact (dist_triangle4 _ (∫ σ, cut hc n σ ∂μ i) (∫ σ, cut hc n σ ∂P) _).trans_lt
    (by rw [dist_comm (∫ σ, cut hc n σ ∂P)]; linarith [hi.cut_error hc hn, hp.cut_error hc hn])

end SecondBound
end
end ConformalQFT.Lattice
