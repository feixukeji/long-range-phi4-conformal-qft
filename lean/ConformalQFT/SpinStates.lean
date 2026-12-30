import ConformalQFT.SpinStatesVolume
import Mathlib.Topology.Order.Monotone

/-! Stationarity of the infinite-volume limits and construction of the plus
state by taking the positive external field down to zero. -/

open MeasureTheory Set Filter Topology
namespace ConformalQFT.Lattice
namespace SpinStates

variable {s g m h : ℝ} {π : State}

lemma shift_continuous (a : Site) : Continuous (SpinTemper.shift a) :=
  continuous_pi fun z => continuous_apply (z+a)

/-- A translate of a fixed cube is eventually contained in the centered cubes.
Compare its moment to the limiting moment and then let the fixed cube grow. -/
private lemma shift_le (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hh : 0 ≤ h)
    (hp : StateLimit (fun r => finiteLaw s g m h (cube r)) atTop π)
    (a : Site) {n : ℕ} (x : Fin n → Site) :
    (∫ σ, ∏ i, σ (x i) ∂π) ≤ ∫ σ, ∏ i, σ (x i+a) ∂π := by
  refine le_of_tendsto (volume_moment hs hg hh hp x) (Eventually.of_forall fun r => ?_)
  rw [← finite_translate hs hg hh (cube r) a n x]
  refine ge_of_tendsto (volume_moment hs hg hh hp (fun i => x i+a)) ?_
  filter_upwards [eventually_subset ((cube r).image (· + a))] with R hR
  exact finite_mono hs hg hh le_rfl hR n _

end SpinStates
open SpinStates

theorem volume_stationary {s g m h : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hh : 0 ≤ h)
    {π : State} (hp : StateLimit (fun n => finiteLaw s g m h (cube n)) atTop π) :
    ∀ a : Site, MeasurePreserving (fun σ : Spin => fun z => σ (z+a)) π π := by
  intro a
  have := hp.1
  have ha := (shift_continuous a).measurable
  have := Measure.isProbabilityMeasure_map (μ := π) ha.aemeasurable
  have hexp (b : ℝ) (x : Site) : Integrable (fun σ => Real.exp (b * |σ x|)) π := by
    obtain ⟨_,_,hb⟩ := volume_exp hs hg m h b
    exact (hb h ⟨hh,le_rfl⟩ π hp x).1
  change MeasurePreserving (SpinTemper.shift a) π π
  refine ⟨ha, state_moments_ext ?_ ?_⟩
  · intro P hP b x
    rcases mem_insert_iff.mp hP with rfl | hP
    · rw [integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop)) ha.aemeasurable]
      exact hexp b (x+a)
    · rw [mem_singleton_iff.mp hP]
      exact hexp b x
  · intro n x
    rw [integral_map ha.aemeasurable (Continuous.aestronglyMeasurable
      (continuous_finsetProd _ fun i _ => continuous_apply (x i)))]
    change (∫ σ, ∏ i, σ (x i + a) ∂π) = _
    refine le_antisymm ?_ (shift_le hs hg hh hp a x)
    simpa only [add_neg_cancel_right] using shift_le hs hg hh hp (-a) (fun i => x i+a)

/-- Every mixed moment is nonnegative and increasing in the positive field,
so its right limit at zero exists. The bounds on `[0,1]` give a state with
exactly these moments. -/
theorem plus_exists {s g : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m : ℝ) :
    ∃ π : State, Plus s g m π := by
  have hv : ∀ h > (0:ℝ), ∃ P : State,
      StateLimit (fun r => finiteLaw s g m h (cube r)) atTop P :=
    fun _ hh => volume_limit hs hg m hh.le
  choose! u hu using hv
  have hp : ∀ᶠ h in 𝓝[>] (0:ℝ), IsProbabilityMeasure (u h) := by
    filter_upwards [self_mem_nhdsWithin] with h hh using (hu h hh).1
  have he (b : ℝ) : ∃ C > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), SpinCompact.ExpBound (u h) b C := by
    obtain ⟨C,hC,hb⟩ := volume_exp hs hg m 1 b
    refine ⟨C,hC,?_⟩
    filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 from one_pos)] with h hh
    exact hb h ⟨hh.1.le,hh.2⟩ _ (hu h hh.1)
  have hm (n : ℕ) (x : Fin n → Site) :
      ∃ M : ℝ, Tendsto (fun h => ∫ σ, ∏ i, σ (x i) ∂u h) (𝓝[>] (0:ℝ)) (𝓝 M) := by
    let F (h : ℝ) := ∫ σ, ∏ i, σ (x i) ∂u h
    have ht (h : ℝ) (hh : 0 < h) := volume_moment hs hg hh.le (hu h hh) x
    have hmono : MonotoneOn F (Ioi 0) := by
      intro h hh h' hh' hle
      exact le_of_tendsto_of_tendsto (ht h hh) (ht h' hh')
        (Eventually.of_forall fun r => finite_mono hs hg (le_of_lt hh) hle
          (Finset.Subset.refl (cube r)) n x)
    have hb : BddBelow (F '' Ioi 0) := by
      refine ⟨0,?_⟩
      rintro _ ⟨h,hh,rfl⟩
      exact ge_of_tendsto (ht h hh) (Eventually.of_forall fun r =>
        ((finite_correlation (m := m) hs hg (le_of_lt hh) (cube r)).2 n x).2)
    exact ⟨_, hmono.tendsto_nhdsGT hb⟩
  obtain ⟨π,hπ,_⟩ := state_of_moments u hp he hm
  exact ⟨π,u,hu,hπ⟩

/-- A lattice shift is continuous in the product topology, so stationarity
passes to the right limit through bounded continuous functions. -/
theorem plus_stationary {s g m : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g)
    {π : State} (hp : Plus s g m π) :
    ∀ a : Site, MeasurePreserving (fun σ : Spin => fun z => σ (z+a)) π π := by
  obtain ⟨u,hu,hπ⟩ := hp
  intro a
  have := hπ.1
  have ha := shift_continuous a
  have := Measure.isProbabilityMeasure_map (μ := π) ha.measurable.aemeasurable
  change MeasurePreserving (SpinTemper.shift a) π π
  refine ⟨ha.measurable, ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_⟩
  rw [integral_map ha.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  let g := f.compContinuous ⟨SpinTemper.shift a,ha⟩
  refine tendsto_nhds_unique_of_eventuallyEq (hπ.2 g) (hπ.2 f) ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hi : MeasurePreserving (SpinTemper.shift a) (u h) (u h) :=
    volume_stationary hs hg (le_of_lt hh) (hu h hh) a
  have he := integral_map (μ := u h) hi.measurable.aemeasurable f.continuous.aestronglyMeasurable
  rw [hi.map_eq] at he
  exact he.symm

end ConformalQFT.Lattice
