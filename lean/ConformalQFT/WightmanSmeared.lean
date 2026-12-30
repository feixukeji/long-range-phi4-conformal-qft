import ConformalQFT.WightmanCutSum

/-! Holomorphic continuation of Euclidean products with the clipping
removed. Both the limiting vectors and all partial approximations obey
the same local polynomial estimate. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1300000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : Word → H} {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    {n : ℕ} {f : Tests n} {r J L R : ℝ} {z : Points n}

def region (n : ℕ) (R : ℝ) := {z : Points n | ∀ i, inside R (z i)}

lemma region_open (n : ℕ) (R : ℝ) : IsOpen (region n R) := by
  simp only [region,inside,Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  exact (isOpen_lt (show Continuous (fun z : Points n => spatial (z i) + 1/R) by
    unfold spatial; fun_prop) (show Continuous (fun z : Points n => (z i 0).im) by fun_prop)).inter
      (isOpen_lt (show Continuous (fun z : Points n => ‖z i 0‖) by fun_prop) continuous_const)

lemma region_sub (hR : 1 ≤ R) : region n R ⊆ gaps n :=
  fun _ hz i => reach_upper (fraction_mem hR).2.le (inside_reach hR (hz i))

lemma eventually_region (hz : z ∈ gaps n) : ∀ᶠ R in atTop, z ∈ region n R := by
  apply eventually_all.mpr
  intro i
  have h := upper_iff.mp (hz i)
  have ht : Tendsto (fun R : ℝ => spatial (z i) + 1/R) atTop (𝓝 (spatial (z i))) := by
    simpa [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_add (spatial (z i))
  exact (ht.eventually (gt_mem_nhds h)).and (eventually_gt_atTop _)

def productBound (n : ℕ) (J L R : ℝ) := growthConst n J * L^n * R^loss n

lemma productBound_pos (n : ℕ) (hj : 0 < J) (hl : 0 < L) (hR : 1 ≤ R) :
    0 < productBound n J L R := by
  have := growth_pos hj n
  have := zero_lt_one.trans_le hR
  unfold productBound
  positivity

def unclipped (V : Word → H) (r L : ℝ) (f : Tests n) (z : Points n) :=
  limUnder atTop (fun k => truncated V r (level L k) f z)

variable (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
  (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν) (hv : RealizesWords ν V)
  (hl : 0 < L) (hj : 0 < J) (hf : Exponential ν L J f) (hr : 0 < r) (hs : Localized r f)

include hi hc he hv hl hj hf hr hs

lemma truncation_limit (hz : z ∈ gaps n) :
    Tendsto (fun k => truncated V r (level L k) f z) atTop (𝓝 (unclipped V r L f z)) := by
  obtain ⟨R,hR,hz'⟩ := ((eventually_ge_atTop (1:ℝ)).and (eventually_region hz)).exists
  have h := cauchySeq_of_dist_le_of_summable (f := fun k => truncated V r (level L k) f z)
    (fun k => major n J L R * series k) (fun k => cut_control hi hc he hv hl hj hf hr hs k hR hz')
    (series_sum.mul_left _)
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete h
  unfold unclipped
  rw [ha.limUnder_eq]
  exact ha

lemma truncation_bound (hR : 1 ≤ R) (hz : z ∈ region n R) (k : ℕ) :
    ‖truncated V r (level L k) f z‖ ≤ productBound n J L R := by
  let g (j : ℕ) := truncated V r (level L j) f z
  let a := major n J L R
  have h (j) : dist (g j) (g (j+1)) ≤ a * series j :=
    cut_control hi hc he hv hl hj hf hr hs j hR hz
  have h₀ : ‖g 0‖ ≤ L^n := by
    simpa only [g,level,Nat.cast_zero,zero_add,mul_one] using
      truncated_norm hv r (level_pos hl 0).le f z
  have hb : dist (g 0) (g k) ≤ a * ∑' j, series j := by
    rw [← tsum_mul_left]
    refine (dist_le_range_sum_dist g k).trans ((Finset.sum_le_sum fun i _ => h i).trans ?_)
    exact (series_sum.mul_left a).sum_le_tsum _ (fun i _ => dist_nonneg.trans (h i))
  rw [dist_eq_norm] at hb
  have ht : L^n ≤ L^n * R^loss n :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR)
  change ‖g k‖ ≤ _
  unfold productBound growthConst
  unfold a major at hb
  linarith only [h₀,hb,ht,norm_sub_norm_le (g k) (g 0),norm_sub_rev (g 0) (g k)]

lemma unclipped_bound (hR : 1 ≤ R) (hz : z ∈ region n R) :
    ‖unclipped V r L f z‖ ≤ productBound n J L R :=
  le_of_tendsto (truncation_limit hi hc he hv hl hj hf hr hs (region_sub hR hz)).norm
    (Eventually.of_forall (truncation_bound hi hc he hv hl hj hf hr hs hR hz))

lemma unclipped_analytic : AnalyticOnNhd ℂ (unclipped V r L f) (gaps n) := by
  intro y hy
  obtain ⟨R,hR,hy'⟩ := ((eventually_ge_atTop (1:ℝ)).and (eventually_region hy)).exists
  exact bounded_limit (l := atTop) (f := fun k => truncated V r (level L k) f) (region_open n R)
    (fun k => (truncated_analytic hi hc hv r _ f).differentiableOn.mono (region_sub hR))
    (fun k _ hz => truncation_bound hi hc he hv hl hj hf hr hs hR hz k)
    (fun _ hz => truncation_limit hi hc he hv hl hj hf hr hs (region_sub hR hz)) y hy'

end
end ConformalQFT.Spacetime.Wick
