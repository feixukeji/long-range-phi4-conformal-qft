import ConformalQFT.SpinUniquenessDeviation

/-! Concentration of the square average in the free state. An upper
bound on its third moment upgrades the one-sided tail estimate. -/

namespace ConformalQFT.Lattice.Uniqueness
open MeasureTheory Set Filter Topology Griffiths Spec SpinCompact SpinStates SpinTemper
noncomputable section
set_option maxHeartbeats 1400000
variable {π : State} {s g m c R : ℝ}

def blockSecond (π : State) (n : ℕ) := second π (fun i : cube n => i.val)

lemma average_sq (π : State) (n : ℕ) :
    (∫ σ, average n σ ^ 2 ∂π) = blockSecond π n := by
  simp only [average,blockSecond,second,div_pow,integral_div,Fintype.card_coe]

lemma avg_sq_int (hi : AllInt π) (n : ℕ) : Integrable (fun σ => average n σ ^ 2) π := by
  simp only [average,div_pow]
  exact (hi.squares_sq _).div_const _

lemma localSq_nn (π : State) : 0 ≤ localSq π := integral_nonneg fun _ => sq_nonneg _

lemma block_lower [IsProbabilityMeasure π] (hi : AllInt π)
    (ht : ∀ a, MeasurePreserving (shift a) π π) (n : ℕ) :
    localSq π ^ 2 ≤ blockSecond π n := by
  have hl := (avg_int hi n).const_mul (2 * localSq π)
  have hh := integral_mono (hl.sub (integrable_const (localSq π ^ 2))) (avg_sq_int hi n)
    (fun σ => show 2 * localSq π * average n σ - localSq π ^ 2 ≤ average n σ ^ 2 by
      nlinarith [sq_nonneg (average n σ - localSq π)])
  rw [integral_sub' hl (integrable_const _),integral_const_mul,integral_const,probReal_univ,
    one_smul,average_stationary hi ht,average_sq] at hh
  linarith

lemma avg_power (hi : AllInt π) (ht : ∀ a, MeasurePreserving (shift a) π π) (n k : ℕ) :
    Integrable (fun σ => average n σ ^ (k+1)) π ∧
      (∫ σ, average n σ ^ (k+1) ∂π) ≤ ∫ σ, σ 0 ^ (2*(k+1)) ∂π := by
  let N := ((cube n).card:ℝ)
  let F (σ : Spin) := (∑ i : cube n, σ i.val ^ (2*(k+1))) / N
  have hn : 0 < N := cube_pos _
  have he (σ : Spin) : average n σ ^ (k+1) ≤ F σ := by
    have h := pow_sum_div_card_le_sum_pow (s := Finset.univ)
      (f := fun i : cube n => σ i.val ^ 2) (fun _ _ => sq_nonneg _) k
    simp only [Finset.card_univ,Fintype.card_coe,← pow_mul] at h
    rw [average,div_pow,pow_succ ((cube n).card:ℝ),div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right h hn.le
  have hx (i : cube n) := hi.power i.val (2*(k+1))
  have hF : Integrable F π := (integrable_finsetSum _ fun i _ => hx i).div_const _
  have hb (σ : Spin) := pow_nonneg (average_nn n σ) (k+1)
  have ha : Integrable (fun σ => average n σ ^ (k+1)) π := by
    refine hF.mono' ((average_cont n).pow _).aestronglyMeasurable (ae_of_all _ fun σ => ?_)
    rw [Real.norm_of_nonneg (hb σ)]
    exact he σ
  refine ⟨ha,(integral_mono ha hF he).trans_eq ?_⟩
  unfold F
  rw [integral_div,integral_finsetSum _ fun i _ => hx i]
  simp_rw [shift_power ht _ (2*(k+1))]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,mul_div_cancel_left₀ _ hn.ne']

private lemma upper_algebra {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hc : c < z) (hR : 0 < R) :
    x^2 ≤ z*x + R * (x-c + max (c-x) 0) + x^3/R := by
  have ht : 0 ≤ x-c + max (c-x) 0 := by linarith [le_max_left (c-x) (0:ℝ)]
  rcases le_total x R with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right h ht, mul_le_mul_of_nonneg_left hc.le hx,
      mul_nonneg hx (le_max_right (c-x) (0:ℝ))]
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [le_div_iff₀ hR,pow_succ x 2]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

lemma free_block_upper [IsProbabilityMeasure π] (hi : AllInt π)
    (ht : ∀ a, MeasurePreserving (shift a) π π) (hc : c < localSq π) (hR : 0 < R) (n : ℕ) :
    blockSecond π n ≤ localSq π ^ 2 +
      R * (localSq π - c + ∫ σ, lowerPart c n σ ∂π) + (∫ σ, σ 0 ^ (2*(2+1)) ∂π)/R := by
  have hl := (avg_int hi n).const_mul (localSq π)
  have hb := (avg_int hi n).sub (integrable_const c)
  have hc' := hb.add ((lowerPart c n).integrable π)
  obtain ⟨hu,hu'⟩ := avg_power hi ht n 2
  have hm := integral_mono (avg_sq_int hi n)
    ((hl.add (hc'.const_mul R)).add (hu.div_const R))
    (fun σ => upper_algebra (average_nn n σ) (localSq_nn π) hc hR)
  rw [average_sq,integral_add' (hl.add (hc'.const_mul R)) (hu.div_const R),
    integral_add' hl (hc'.const_mul R),integral_div,integral_const_mul,
    integral_const_mul,integral_add' hb ((lowerPart c n).integrable π),
    integral_sub' (avg_int hi n) (integrable_const _),integral_const,probReal_univ,
    one_smul,average_stationary hi ht,← sq] at hm
  exact hm.trans (add_le_add_right (div_le_div_of_nonneg_right hu' hR.le) _)

theorem free_concentration (hs : s ∈ Ioo (3/4:ℝ) 1) (hg : 0 < g) (hp : Free s g m π) :
    Tendsto (blockSecond π) atTop (𝓝 (localSq π ^ 2)) := by
  have := hp.1
  have hi := volume_all (basic_range hs) hg le_rfl hp
  have ht : ∀ a, MeasurePreserving (shift a) π π := volume_stationary (basic_range hs) hg le_rfl hp
  have hb := hp.gibbs (basic_range hs) hg
  refine tendsto_order.mpr ⟨fun b h => Eventually.of_forall fun n =>
    h.trans_le (block_lower hi ht n),fun b h => ?_⟩
  let z := localSq π
  let M := ∫ σ, σ 0 ^ (2*(2+1)) ∂π
  have hlim : Tendsto (fun R : ℝ => M/R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨R,hR,hM⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hlim.eventually_lt_const (sub_pos.mpr h))).exists
  let c := z - (b - z^2 - M/R) / (2*R)
  have hc : c < localSq π := sub_lt_self _ (div_pos (sub_pos.mpr hM) (by positivity))
  have he : z^2 + R * (z-c+0) + M/R < b := by
    unfold c
    rw [add_zero,sub_sub_cancel,show R * ((b-z^2-M/R)/(2*R)) = (b-z^2-M/R)/2 by field_simp]
    change M/R < b-z^2 at hM
    linarith
  have hl := (lower_vanish hs hg hp hb hc).const_add (z-c)
  filter_upwards [(((hl.const_mul R).const_add (z^2)).add_const (M/R)).eventually_lt_const he]
    with n hn
  exact (free_block_upper hi ht hc hR n).trans_lt hn

end
end ConformalQFT.Lattice.Uniqueness
