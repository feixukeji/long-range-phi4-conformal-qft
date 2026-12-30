import ConformalQFT.SpinScalingLocal

/-! Tightness on a common real-scale tail. First control all finite truncations
using the dyadic cost, and then use pointwise convergence of the lattice sum. -/

open MeasureTheory ConformalPhi4 Filter Topology Set
open scoped ENNReal
namespace ConformalQFT.Lattice.SpinScaling
open ConformalPhi4.Flow ConformalPhi4.Limit FieldBorel WeakConv
noncomputable section

variable {Δ Λ B : ℝ} {π : State} [IsProbabilityMeasure π] {ν : Law}

def LocalBound (Δ Λ : ℝ) (π : State) (B : ℝ) := ∀ E : Finset Site, ∀ i : ℕ, ∀ y : E3,
  Integrable (fun σ => |localAt i (truncation Δ Λ E σ) y|) π ∧
    (∫ σ, |localAt i (truncation Δ Λ E σ) y| ∂π) ≤ 512^i * (B+B)

private lemma cost_moment (hB : 0 ≤ B) (hl : LocalBound Δ Λ π B)
    (E : Finset Site) (j : ℕ) :
    Integrable (fun σ => cost (truncation Δ Λ E σ) j) π ∧
    (∫ σ, cost (truncation Δ Λ E σ) j ∂π) ≤ 2 * avgCost B := by
  have hz : avg4 (fun _ => 0) = 0 := by simp [avg4]
  have hi : Integrable (fun _ : Spin => avg4 (fun _ => 0)) π := integrable_const _
  have ha : (∫ _ : Spin, avg4 (fun _ => 0) ∂π) ≤ 0 := by simp [hz]
  have h := decomp_moment (p := fun _ : Spin => fun _ => 0) (j := j)
    hi ha hB (fun i _ => hl E i) (truncation_meas Δ Λ E)
  simp only [cost_eq]
  simpa only [mul_zero, zero_add] using h

private def bad (Δ Λ : ℝ) (N : ℕ) (E : Finset Site) :=
  {σ : Spin | truncation Δ Λ E σ ∉ KK R3 16 N}

set_option maxRecDepth 6000 in
private lemma bad_le (hB : 0 ≤ B) (hl : LocalBound Δ Λ π B)
    {N : ℕ} (hN : 0 < N) (E : Finset Site) :
    π (bad Δ Λ N E) ≤ ENNReal.ofReal (2 * avgCost B / N) := by
  let A (j : ℕ) := {σ : Spin | (N:ℝ) ≤ cost (truncation Δ Λ E σ) j}
  have hm : Monotone A := fun i j hij σ hσ => le_trans hσ (cost_mono _ hij)
  have hsub : bad Δ Λ N E ⊆ ⋃ j, A j := by
    intro σ hσ
    by_contra hn
    have hc (j) : cost (truncation Δ Λ E σ) j ≤ N :=
      le_of_not_ge fun h => hn (mem_iUnion.mpr ⟨j,h⟩)
    exact hσ fun f => atoms_bound E (fun z => Λ⁻¹ • embed z) (fun z => Λ^(Δ-3) * σ z) hc f
  refine (measure_mono hsub).trans ?_
  rw [hm.measure_iUnion]
  refine iSup_le fun j => ?_
  obtain ⟨hi,hb⟩ := cost_moment hB hl E j
  have hn (σ) : 0 ≤ cost (truncation Δ Λ E σ) j := by
    rw [cost_eq]; exact decompCost_pos ..
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hn) hi (N:ℝ)
  rw [← ofReal_measureReal (μ := π)]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by exact_mod_cast hN : (0:ℝ) < N)).mpr
    ((mul_comm ..).le.trans (h.trans hb)))

omit [IsProbabilityMeasure π] in
private lemma measure_eventually_le (A : Finset Site → Set Spin) {ε : ℝ≥0∞}
    (h : ∀ E, π (A E) ≤ ε) :
    π {σ | ∀ᶠ E in atTop, σ ∈ A E} ≤ ε := by
  let U (E : Finset Site) := {σ | ∀ F ≥ E, σ ∈ A F}
  have hm : Monotone U := fun _ _ hef _ hσ F hF => hσ F (hef.trans hF)
  refine (measure_mono (t := ⋃ E, U E) (fun σ hσ =>
    mem_iUnion.mpr (eventually_atTop.mp hσ))).trans ?_
  rw [hm.measure_iUnion]
  exact iSup_le fun E => (measure_mono (show U E ⊆ A E from fun _ hx => hx E le_rfl)).trans (h E)

set_option maxRecDepth 6000 in
/-- A failure of the closed bound has a single witnessing test, and therefore
persists in every sufficiently large finite truncation. -/
theorem field_tail (ht : Tempered π) (hΛ : 0 < Λ) (hB : 0 ≤ B) (hl : LocalBound Δ Λ π B)
    {N : ℕ} (hN : 0 < N) :
    (π.map (SpinField.value Δ Λ)) (KK R3 16 N)ᶜ ≤ ENNReal.ofReal (2 * avgCost B / N) := by
  rw [Measure.map_apply (SpinField.measurable Δ Λ)
    (KK_compact 16 N).isClosed.measurableSet.compl]
  refine le_trans (measure_mono_ae ?_)
    (measure_eventually_le (bad Δ Λ N) (bad_le hB hl hN))
  filter_upwards [ht.2] with σ hσ
  intro hx
  change ¬∀ f : Test, |SpinField.value Δ Λ σ f| ≤ N * SchwartzSep.P R3 16 f at hx
  obtain ⟨f,hf⟩ := not_forall.mp hx
  have hlim : Tendsto (fun E : Finset Site => truncation Δ Λ E σ f) atTop
      (𝓝 (SpinField.value Δ Λ σ f)) := SpinField.hasSum Δ hΛ hσ f
  exact (hlim.abs.eventually (lt_mem_nhds (lt_of_not_ge hf))).mono fun E hE h =>
    (not_le_of_gt hE) (h f)

/-- Tightness of all laws after a fixed positive scale threshold. -/
theorem tight (ht : Tempered π)
    (hs : ∀ a : Site, MeasurePreserving (fun σ : Spin => fun z => σ (z+a)) π π)
    (hp : PairMoments π)
    (h₂ : ∀ f : Test, HasCompactSupport f →
      Tendsto (fun Λ => ∫ σ, (sampled Δ Λ f σ)^2 ∂π) atTop (𝓝 (∫ φ, (φ f)^2 ∂ν))) :
    ∃ R : ℝ, IsTightMeasureSet ((fun Λ => π.map (SpinField.value Δ Λ)) '' Ici R) := by
  obtain ⟨B,hB,h⟩ := local_uniform hs hp h₂
  obtain ⟨R,hR⟩ := eventually_atTop.mp (h.and (eventually_gt_atTop (0:ℝ)))
  refine ⟨R,isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun δ hδ => ?_⟩
  have hl : Tendsto (fun N : ℕ => ENNReal.ofReal (2 * avgCost B / N)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat _)
  obtain ⟨N,hN,hδN⟩ := ((eventually_gt_atTop (0:ℕ)).and (hl.eventually_le_const hδ)).exists
  refine ⟨_,KK_compact (E := R3) 16 N,?_⟩
  rintro _ ⟨Λ,hΛ,rfl⟩
  exact (field_tail ht (hR Λ hΛ).2 hB (hR Λ hΛ).1 hN).trans hδN

end
end ConformalQFT.Lattice.SpinScaling
