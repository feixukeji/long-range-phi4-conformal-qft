import ConformalQFT.SpinUniquenessPlusVariance

/-! Equality of the plus and free square densities. The block variance
vanishes in each copy independently, after which the auxiliary parameter
in the finite-graph inequality can be sent to zero. -/

namespace ConformalQFT.Lattice.Uniqueness
open MeasureTheory Set Filter Topology SpinCompact SpinTemper
noncomputable section
set_option maxHeartbeats 1400000
variable {s g m : ℝ} {π ρ : State}

theorem plus_free_square (hs : s ∈ Ioo (3/4:ℝ) 1) (hg : 0 < g)
    (hp : Plus s g m π) (hr : Free s g m ρ) :
    localSq π = localSq ρ := by
  have hs' := basic_range hs
  have ht : ∀ a, MeasurePreserving (shift a) π π := plus_stationary hs' hg hp
  have hr' : ∀ a, MeasurePreserving (shift a) ρ ρ := volume_stationary hs' hg le_rfl hr
  have hi := plus_all hs' hg hp
  have hj := volume_all hs' hg le_rfl hr
  have hl := free_minimum hs hg hr (hp.gibbs hs' hg) ht hi
  let d := localSq π - localSq ρ
  have hd : 0 ≤ d := sub_nonneg.mpr hl
  obtain ⟨C,hC,hb⟩ := spin_exponential hs' hg m 1 1
  have hn (t : ℝ) (ht' : 0 < t) (n : ℕ) :
      d^3 ≤ Tangle.error (2000000*C) d t (cube n).card +
        3/t * ((blockSecond π n - localSq π ^ 2) + (blockSecond ρ n - localSq ρ ^ 2)) := by
    let v : cube n := ⟨0,cube_origin n⟩
    have : Nonempty ↥(cube n) := ⟨v⟩
    have hu := Tangle.plus_gap hs' hg hp hr hC.le hb hd ht' v
    rw [Tangle.lhs,Tangle.fluct,spread,diff,stationary_first hi ht,stationary_first hj hr'] at hu
    unfold d blockSecond at *
    linarith only [hu]
  have hπ := (plus_concentration hs hg hp).sub_const (localSq π ^ 2)
  have hρ := (free_concentration hs hg hr).sub_const (localSq ρ ^ 2)
  have hv := hπ.add hρ
  simp only [sub_self,add_zero] at hv
  have he (t : ℝ) (ht' : 0 < t) : d^3 ≤ 39*(2000000*C)*t := by
    have hzero : Tendsto (fun n => (16 + 3/2*d + 3/2/t)*(2000000*C) /
        (cube n).card) atTop (𝓝 0) := tendsto_const_nhds.div_atTop cube_top
    have hconv := (hzero.const_add (39*(2000000*C)*t)).add (hv.const_mul (3/t))
    simp only [mul_zero,add_zero] at hconv
    exact ge_of_tendsto hconv (Eventually.of_forall (hn t ht'))
  refine le_antisymm (le_of_not_gt fun h => ?_) hl
  have hl' : Tendsto (fun t : ℝ => 39*(2000000*C)*t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [id_eq,mul_zero] using
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).const_mul
        (39*(2000000*C))
  have hh := ge_of_tendsto hl' (eventually_mem_nhdsWithin.mono fun t ht => he t ht)
  exact (pow_pos (show 0 < d from sub_pos.mpr h) 3).not_ge hh

end
end ConformalQFT.Lattice.Uniqueness
