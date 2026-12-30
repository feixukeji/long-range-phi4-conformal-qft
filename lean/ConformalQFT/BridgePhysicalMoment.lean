import ConformalQFT.BridgePhysicalCut

/-! Pass Laplace transforms through the two weak limits. A bound for
the doubled test controls the second moment. The threshold in the
volume variable is allowed to depend on both cutoff indices. -/
namespace ConformalQFT.Lattice.Bridge.Physical
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Abstract (lap HasExp)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

variable {ι : Type} {l : Filter ι} [l.NeBot] {μ : ι → ConformalQFT.Law}
    {ν : ConformalQFT.Law} [∀ i, IsProbabilityMeasure (μ i)] [IsProbabilityMeasure ν]

lemma weak_lap (hw : WeakLim μ l ν) (hi : ∀ i, HasExp (μ i))
    (hb : ∀ f : Test, HasCompactSupport f → ∃ B : ℝ, ∀ᶠ i in l, lap (μ i) f ≤ B) :
    HasExp ν ∧ ∀ f : Test, HasCompactSupport f →
      Tendsto (fun i => lap (μ i) f) l (𝓝 (lap ν f)) := by
  have pass (f : Test) (hf : HasCompactSupport f) :
      Integrable (fun φ => Real.exp (φ f)) ν ∧
      Tendsto (fun i => lap (μ i) f) l (𝓝 (lap ν f)) := by
    have hf' : HasCompactSupport (f+f : Test) := hf.add hf
    obtain ⟨B,hB⟩ := hb _ hf'
    exact Limit.weak_moment hw (FieldBorel.cont_ev f).rexp (fun _ => (Real.exp_pos _).le)
      (fun i => hi i f hf) (fun i => by simp only [Limit.exp_sq]; exact hi i _ hf')
      (B := B) (by simp only [Limit.exp_sq]; exact hB)
  exact ⟨fun f hf => (pass f hf).1,fun f hf => (pass f hf).2⟩

lemma two_limits {cut : ι → ℕ → ConformalQFT.Law} [∀ i q, IsProbabilityMeasure (cut i q)]
    (hc : ∀ i, WeakLim (cut i) atTop (μ i)) (hw : WeakLim μ l ν)
    (hi : ∀ i q, HasExp (cut i q))
    (hb : ∀ f : Test, HasCompactSupport f → ∃ B : ℝ, ∀ i, ∀ᶠ q in atTop, lap (cut i q) f ≤ B)
    (f : Test) (hf : HasCompactSupport f) :
    (∀ i, Tendsto (fun q => lap (cut i q) f) atTop (𝓝 (lap (μ i) f))) ∧
      Tendsto (fun i => lap (μ i) f) l (𝓝 (lap ν f)) := by
  have first (i : ι) := weak_lap (hc i) (hi i) (fun g hg => by
    obtain ⟨B,hB⟩ := hb g hg
    exact ⟨B,hB i⟩)
  refine ⟨fun i => (first i).2 f hf,(weak_lap hw (fun i => (first i).1) ?_).2 f hf⟩
  intro g hg
  obtain ⟨B,hB⟩ := hb g hg
  exact ⟨B,Eventually.of_forall fun i => le_of_tendsto ((first i).2 g hg) (hB i)⟩

end
end ConformalQFT.Lattice.Bridge.Physical
