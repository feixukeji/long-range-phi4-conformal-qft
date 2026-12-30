import ConformalQFT.BridgePassMoment

/-! Joint convergence of the scalar and the mark for fixed compactly
supported densities. Support is transported before each integration. -/
namespace ConformalQFT.Lattice.Bridge.Pass
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open FluctuationLaw (smearSource)
open Mesh.Quotient.Ordinary (Layer Data DataLimit PatchWeak Factors Counters MarkLimit
  OnMark Loc charge_limit apply_moves exponent_moves error_moves unit_limit initial_moves
  loc_const run_support)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
set_option Elab.async false
attribute [local irreducible] Mesh.Quotient.Ordinary.corner BMS.finiteStep

variable {L : ℕ} {κ α : ℝ} {B : Finset Blk} {j : E3 → ℝ}

lemma update_limit {u t : ℕ → Layer} {v : Layer} {p : ℕ → Data} {p' : Data}
    [∀ i, IsProbabilityMeasure (u i).P] [IsProbabilityMeasure v.P]
    (ho : Odd L) (hk : 0 < κ) (ha : 0 < α) (ε : ℝ)
    (hw : PatchWeak (fun n => (u n).P) v.P)
    (hm : Mesh.Quotient.Ordinary.Moments κ α (fun n => (u n).P))
    (h : Factors κ α u v) (hc : Counters L u v) (ht : Factors κ α t v)
    (hj : Volume.Located B j) (hd : DataLimit p p')
    (hs : ∀ n Y, ¬ B ⊆ Y → (p n).2 Y = 0)
    (hg : ∀ X, Volume.Level X → OnMark κ X (fun n => (p n).2 X)) :
    DataLimit (fun n => Mesh.Quotient.Ordinary.update L ε (u n) (t n) B (smearSource j) (p n))
      (Mesh.Quotient.Ordinary.update L ε v v B (smearSource j) p') := by
  have hW : MarkLimit κ α B (fun n => (p n).2) p'.2 :=
    ⟨hs,fun X hx => ⟨hd.2 X,(hg X hx).shift hk ha⟩⟩
  have h₀ := charge_limit ho hk ha hw hm hW
  have hj' := smear_moves hj
  obtain ⟨hex,herr⟩ := source_bounds hk ha hj
  refine ⟨hd.1.add h₀,fun X r hr φ ψ hφ => ?_⟩
  have h₁ := apply_moves ho hk ha ε h hc hw hm hW (exponent_moves hj') hex X r hr hφ
  have h₂ := initial_moves ht L (Volume.nextRegion L B) X (loc_const 0) r hr hφ
  have h₃ := apply_moves ho hk ha ε h hc hw hm (unit_limit ho hk ha h B) (error_moves hj')
    herr X r hr hφ
  exact (h₁.sub ((h₀.comp hr).mul h₂)).add ((hd.1.comp hr).mul h₃)

theorem run_limit {φ : ℕ → Sm} {ψ : Sm} {u : ℕ → ℕ → Layer} {v : Layer}
    [∀ n i, IsProbabilityMeasure (u n i).P] [IsProbabilityMeasure v.P]
    (ho : Odd L) (hk : 0 < κ) (ha : 0 < α) (ε : ℝ)
    (hw : ∀ i, PatchWeak (fun n => (u n i).P) v.P)
    (hm : ∀ i, Mesh.Quotient.Ordinary.Moments κ α (fun n => (u n i).P))
    (h : ∀ i, Factors κ α (fun n => u n i) v)
    (hc : ∀ i, Counters L (fun n => u n i) v)
    (hj : Volume.Located B j) (hφ : Loc φ ψ)
    (hg : ∀ i X, Volume.Level X → OnMark κ X
      (fun n => (Mesh.Quotient.Ordinary.run L ε (u n) B (smearSource j) (φ n) i).2 X)) (i : ℕ) :
    DataLimit (fun n => Mesh.Quotient.Ordinary.run L ε (u n) B (smearSource j) (φ n) i)
      (Mesh.Quotient.Ordinary.run L ε (fun _ => v) B (smearSource j) ψ i) := by
  induction i with
  | zero => exact ⟨tendsto_const_nhds,fun X => initial_moves (h 0) L B X hφ⟩
  | succ i ih =>
    obtain ⟨k,hk',he⟩ := Agree.density ho ε hj i
    simp only [Mesh.Quotient.Ordinary.run,he]
    exact update_limit (u := fun n => u n i) (t := fun n => u n (i+1))
      ho hk ha ε (hw i) (hm i) (h i) (hc i) (h (i+1)) hk' ih
      (fun n => run_support L ε (u n) B (smearSource j) (φ n) i) (hg i)

end
end ConformalQFT.Lattice.Bridge.Pass
