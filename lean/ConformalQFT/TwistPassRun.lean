import ConformalQFT.TwistPassUpdate

/-! Induction in the number of marked steps. The same limiting layer
is used at each step, and the field translations are only needed at zero. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Ordinary
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (nextRegion regionAt)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option Elab.async false
attribute [local irreducible] corner BMS.finiteStep

lemma run_support (L : ℕ) (ε : ℝ) (u : ℕ → Layer) (D : Finset Blk) (j : Sm → ℝ)
    (φ : Sm) (i : ℕ) (X : Finset Blk) (hn : ¬ regionAt L D i ⊆ X) :
    (run L ε u D j φ i).2 X = 0 := by
  cases i with
  | zero => exact initial_support L (u 0) D φ X hn
  | succ i =>
    rw [Volume.regionAt_succ] at hn
    rw [run]
    exact update_support _ _ _ _ _ _ hn

variable {L : ℕ} {κ α ε : ℝ} {D : Finset Blk}
    {j : ℕ → Sm → ℝ} {j' : Sm → ℝ} {M : ℝ} {φ : ℕ → Sm} {ψ : Sm}
    {u : ℕ → ℕ → Layer} {v : Layer}

theorem run_limit [∀ n i, IsProbabilityMeasure (u n i).P] [IsProbabilityMeasure v.P]
    (ho : Odd L) (hk : 0 < κ) (ha : 0 < α) (ε : ℝ)
    (hw : ∀ i, PatchWeak (fun n => (u n i).P) v.P)
    (hm : ∀ i, Moments κ α (fun n => (u n i).P))
    (h : ∀ i, Factors κ α (fun n => u n i) v)
    (hc : ∀ i, Counters L (fun n => u n i) v)
    (hj : Moves j j') (hb : ∀ᶠ n in atTop, Atomic D (j n) M) (hφ : Loc φ ψ)
    (hg : ∀ i (X : Finset Blk), (∀ x ∈ X, x.lev = 0) →
      OnMark κ X (fun n => (run L ε (u n) D (j n) (φ n) i).2 X)) (i : ℕ) :
    DataLimit (fun n => run L ε (u n) D (j n) (φ n) i)
      (run L ε (fun _ => v) D j' ψ i) := by
  induction i with
  | zero => exact ⟨tendsto_const_nhds,fun X => initial_moves (h 0) L D X hφ⟩
  | succ i ih =>
    have hb' := hb.mono fun _ hn => hn.iterate ho ε i
    simp only [run]
    exact update_limit (u := fun n => u n i) (t := fun n => u n (i+1))
      ho hk ha (hw i) (hm i) ε (h i) (hc i) (h (i+1)) (source_moves ho ε hj i) hb' ih
      (fun n => run_support L ε (u n) D (j n) (φ n) i) (hg i)

end
end ConformalQFT.Lattice.Mesh.Quotient.Ordinary
