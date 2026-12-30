import ConformalQFT.BridgePhysicalMoment

/-! The reference-shell reading is the physical Laplace transform.
The two cutoff indices tend to infinity independently. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200

/-- The convergence in `n` can have a different threshold for every `i`. -/
lemma Physical.read_limit {v : ℕ × ℕ → ℂ} {c : ℂ} {z : ℕ → ℕ → ℂ} {w : ℕ → ℂ}
    {e : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 c))
    (hz : ∀ i, Tendsto (fun n => z n i) atTop (𝓝 (w i))) (he : Tendsto e atTop (𝓝 0))
    (hr : ∀ n i, ‖v (n,i) - z n i‖ ≤ e i) : Tendsto w atTop (𝓝 c) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  have h₃ : 0 < δ/3 := by positivity
  obtain ⟨p,hp⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hv _ h₃)
  filter_upwards [eventually_ge_atTop p.2,he.eventually_lt_const h₃] with i hi hi'
  obtain ⟨n,hn,hn'⟩ := ((eventually_ge_atTop p.1).and
    (Metric.tendsto_nhds.mp (hz i) _ h₃)).exists
  have h₁ : dist (w i) (z n i) < δ/3 := (dist_comm ..).trans_lt hn'
  have h₂ : dist (z n i) (v (n,i)) < δ/3 := by
    rw [dist_comm,dist_eq_norm]
    exact (hr n i).trans_lt hi'
  have h₄ := hp (n,i) ⟨hn,hi⟩
  exact (dist_triangle4 _ (z n i) (v (n,i)) _).trans_lt (by linarith only [h₁,h₂,h₄])

theorem physical {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε b m : ℝ}
    (A : D.Dynamics P ε) [NeZero P.L] {ν : ConformalQFT.Law} (hb : 0 < b)
    (h : D.IsLimit (dim ε) b m P.L ν)
    (hu : ∀ f : Test, HasCompactSupport f → ∃ M ≥ (0:ℝ), ∀ n i : ℕ, ∃ z : ℂ, ‖z‖ ≤ M ∧
      Near P.L ε n (n+(i+1)) b m A.J.D.C A.J.D.C f z M)
    (f : Test) (hf : HasCompactSupport f) {z : ℕ → ℕ → ℂ} {w : ℕ → ℂ} {e : ℕ → ℝ}
    (hz : ∀ i, Tendsto (fun n => z n i) atTop (𝓝 (w i))) (he : Tendsto e atTop (𝓝 0))
    (hr : ∀ n i, Near P.L ε n (n+(i+1)) b m A.J.D.C A.J.D.C f (z n i) (e i)) :
    Tendsto w atTop (𝓝 ((∫ φ, Real.exp (φ f) ∂ν : ℝ):ℂ)) := by
  obtain ⟨cut,vol,hcut,hvol,hν,hw⟩ := h
  let μ := fun p : ℕ × ℕ => vol p.1 (p.2+1)
  let γ := fun p : ℕ × ℕ => cut p.1 (p.2+1)
  have hμ (p : ℕ × ℕ) : IsProbabilityMeasure (μ p) := (hvol p.1 (p.2+1)).1
  have hγ (p : ℕ × ℕ) (q : ℕ) : IsProbabilityMeasure (γ p q) := by
    obtain ⟨_,_,_,_,_,_,hp,_⟩ := hcut p.1 (p.2+1) q
    exact hp
  have hs : Tendsto (fun p : ℕ × ℕ => (p.1,p.2+1)) atTop atTop :=
    tendsto_atTop.mpr fun p => (eventually_ge_atTop p).mono fun x hx =>
      ⟨hx.1,hx.2.trans (Nat.le_succ x.2)⟩
  have hw' : WeakLim μ atTop ν := fun G => (hw G).comp hs
  have hB (g : Test) (hg : HasCompactSupport g) :
      ∃ B : ℝ, ∀ p, ∀ᶠ q in atTop, Abstract.lap (γ p q) g ≤ B := by
    obtain ⟨M,_,hM⟩ := hu g hg
    refine ⟨M+M,fun p => ?_⟩
    obtain ⟨u,hu',hne⟩ := hM p.1 p.2
    exact Physical.cut_bound A hb hg hne hu' (hcut p.1 (p.2+1))
  obtain ⟨h₁,h₂⟩ := Physical.two_limits (cut := γ)
    (fun p => (hvol p.1 (p.2+1)).2) hw'
    (fun p q => Physical.cut_exp hb (hcut p.1 (p.2+1) q)) hB f hf
  refine Physical.read_limit (v := fun p => (Abstract.lap (μ p) f : ℂ))
    ((Complex.continuous_ofReal.tendsto _).comp h₂) hz he ?_
  intro n i
  have ht := (Complex.continuous_ofReal.tendsto _).comp (h₁ (n,i))
  exact le_of_tendsto (ht.sub_const (z n i)).norm
    (Physical.near_cut A hb hf (hr n i) (hcut n (i+1)))

end
end ConformalQFT.Lattice.Bridge
