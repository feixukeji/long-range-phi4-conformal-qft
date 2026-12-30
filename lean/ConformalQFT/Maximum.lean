import ConformalQFT.MaximumIncrements

/-! Uniform moments of the maximum of a Gaussian field on any unit ball. -/

namespace ConformalQFT.Sample
open ConformalPhi4 MeasureTheory Filter Topology
open scoped ENNReal
open private Process.moment Process.moment_nonneg from ConformalQFT.ProcessMoments
noncomputable section

namespace Chaining

/-- Integrate the upper bound without choosing a maximizing level measurably. -/
private lemma integrate_witness {μ : Measure Sample} {f g : Sample → ℝ}
    {H : ℕ → Sample → ℝ} (hf : Measurable f) (hf₀ : ∀ ω, 0 ≤ f ω)
    (hg₀ : ∀ ω, 0 ≤ g ω) (hH₀ : ∀ n ω, 0 ≤ H n ω)
    {L : ℝ} {c : ℕ → ℝ} (hL : 0 ≤ L) (hc : ∀ n, 0 ≤ c n) (hsum : Summable c)
    (hg : Integrable g μ ∧ (∫ ω, g ω ∂μ) ≤ L)
    (hH : ∀ n, Integrable (H n) μ ∧ (∫ ω, H n ω ∂μ) ≤ c n)
    (hw : ∀ ω, f ω ≤ g ω ∨ ∃ n, f ω ≤ H n ω) :
    Integrable f μ ∧ (∫ ω, f ω ∂μ) ≤ L + ∑' n, c n := by
  have hl : (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ) ≤ ENNReal.ofReal (L + ∑' n, c n) := by
    rw [ENNReal.ofReal_add hL (tsum_nonneg hc), ENNReal.ofReal_tsum_of_nonneg hc hsum]
    calc
      _ ≤ ∫⁻ ω, ENNReal.ofReal (g ω) + ∑' n, ENNReal.ofReal (H n ω) ∂μ := by
        refine lintegral_mono fun ω => ?_
        rcases hw ω with h | ⟨n, h⟩
        · exact (ENNReal.ofReal_le_ofReal h).trans le_self_add
        · exact ((ENNReal.ofReal_le_ofReal h).trans (ENNReal.le_tsum n)).trans le_add_self
      _ ≤ _ := by
        rw [lintegral_add_left' hg.1.aemeasurable.ennreal_ofReal,
          lintegral_tsum (fun n => (hH n).1.aemeasurable.ennreal_ofReal),
          ← ofReal_integral_eq_lintegral_ofReal hg.1 (ae_of_all _ hg₀)]
        refine add_le_add (ENNReal.ofReal_le_ofReal hg.2) (ENNReal.tsum_le_tsum fun n => ?_)
        rw [← ofReal_integral_eq_lintegral_ofReal (hH n).1 (ae_of_all _ (hH₀ n))]
        exact ENNReal.ofReal_le_ofReal (hH n).2
  have hn : 0 ≤ᵐ[μ] f := ae_of_all _ hf₀
  have hi : Integrable f μ :=
    (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable hn).mp
      (hl.trans_lt ENNReal.ofReal_lt_top).ne
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg hL (tsum_nonneg hc))] at hl
  exact ⟨hi, hl⟩

/-- Choose a sufficiently high even moment after fixing the geometric
thresholds for the normalized increments. -/
private lemma parameters (N a : ℕ) :
    ∃ (r : ℝ) (m : ℕ), 0 < r ∧ r < 1 ∧ a ≤ 2*m ∧
      (N : ℝ)^2 * (rate / r^2)^m < 1 := by
  have h := rate_pos
  have hs : Real.sqrt rate < 1 := by
    simpa using (Real.sqrt_lt_sqrt_iff h.le).mpr rate_lt_one
  obtain ⟨r, h₁, h₂⟩ := exists_between hs
  have hr := (Real.sqrt_nonneg _).trans_lt h₁
  have hq : rate / r^2 < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith [Real.sq_sqrt h.le, Real.sqrt_nonneg rate]
  have ht : Tendsto (fun m : ℕ => (N : ℝ)^2 * (rate / r^2)^m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq).const_mul ((N : ℝ)^2)
  obtain ⟨m, hm, hma⟩ := ((ht.eventually (gt_mem_nhds zero_lt_one)).and
    (eventually_ge_atTop a)).exists
  exact ⟨r, m, hr, h₂, by omega, hm⟩

end Chaining

open Chaining

/-- For a fixed bound on the variance and on the increment variances, the
constant is uniform in the law, the covariance kernel and the ball center. -/
theorem maximum_moments (B : ℝ) (hB : 0 < B) (a : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {μ : Measure Sample} [IsProbabilityMeasure μ] {K : R3 → ℝ},
      GaussianCoordinates μ obs (fun x y => K (x-y)) → K 0 ≤ B →
      (∀ z, K 0 - K z ≤ B*‖z‖^(1/4:ℝ)) → ∀ x : R3,
      Integrable (fun ω => (maximum x ω)^a) μ ∧ (∫ ω, (maximum x ω)^a ∂μ) ≤ C := by
  obtain ⟨N, s, p, -, hs, hp⟩ := Process.exists_nets
  obtain ⟨r, m, hr, hr', ha, hq⟩ := parameters N a
  let q := (N : ℝ)^2 * (rate / r^2)^m
  let A := N * scale B ^ m * Process.moment m
  let L := 1 + B ^ m * Process.moment m
  have hm := Process.moment_nonneg m
  have hq₀ : 0 ≤ q := by have := rate_pos; unfold q; positivity
  have hA : 0 ≤ A := by have := scale_pos hB; unfold A; positivity
  have hL : 0 < L := by unfold L; positivity
  have hsum : Summable (fun n : ℕ => A * q^n) :=
    (summable_geometric_of_lt_one hq₀ hq).mul_left _
  have hc (n : ℕ) : 0 ≤ A * q^n := by positivity
  have hd := factor_pos hr'
  refine ⟨factor r ^ a * (L + ∑' n : ℕ, A * q^n),
    mul_pos (pow_pos hd _) (add_pos_of_pos_of_nonneg hL (tsum_nonneg hc)), ?_⟩
  intro μ hμ K g h₀ hb x
  let f := fun ω => (maximum x ω / factor r)^a
  have hf : Measurable f := ((continuous_maximum x).div_const _).pow _ |>.measurable
  have hf₀ (ω) : 0 ≤ f ω :=
    pow_nonneg (div_nonneg (zero_le_one.trans (one_le_maximum _ _)) hd.le) _
  obtain ⟨hi, he⟩ := integrate_witness hf hf₀ (fun ω => by positivity)
    (level_nonneg hr s x m) hL.le hc hsum (starting_moment g h₀ (x + p 0 0) m)
    (level_moment g hB hb hs x hr m) (witness (by simpa using hs 0) hp ha hr hr' x)
  have eq : (fun ω => (maximum x ω)^a) = fun ω => factor r ^ a * f ω := by
    funext ω
    unfold f
    rw [← mul_pow, mul_div_cancel₀ _ hd.ne']
  rw [eq, integral_const_mul]
  exact ⟨hi.const_mul _, mul_le_mul_of_nonneg_left he (pow_nonneg hd.le _)⟩

end
end ConformalQFT.Sample
