import ConformalQFT.TwistPassCorner
import ConformalQFT.TwistPassSource

/-! Convergence of the projected scalar and of the updated marked
activity, with the correction carried by the unshifted unit. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Ordinary
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (nextRegion block)
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 5900
set_option Elab.async false
attribute [local irreducible] corner BMS.finiteStep

variable {L : ℕ} {κ α ε : ℝ} {D X : Finset Blk} {W : ℕ → Mark} {W' : Mark}
    {j : ℕ → Sm → ℝ} {j' : Sm → ℝ} {M : ℝ}
    {u t : ℕ → Layer} {v a : Layer} {p : ℕ → Data} {p' : Data}

lemma apply_support (L : ℕ) (ε : ℝ) (u : Layer) (j : Sm → ℂ) (W : Mark)
    (hn : ¬ nextRegion L D ⊆ X) : applyMark L ε u D j W X = 0 := by
  funext φ
  exact if_neg (fun h => hn h.2)

lemma update_support (L : ℕ) (ε : ℝ) (u v : Layer) (j : Sm → ℝ) (p : Data)
    (hn : ¬ nextRegion L D ⊆ X) : (update L ε u v D j p).2 X = 0 := by
  simp only [update,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,apply_support L ε _ _ _ hn,
    initial_support L v _ _ X hn,smul_zero,sub_zero,add_zero]

def DataLimit (p : ℕ → Data) (q : Data) :=
  Tendsto (fun n => (p n).1) atTop (𝓝 q.1) ∧ ∀ X, Moves (fun n => (p n).2 X) (q.2 X)

variable [∀ i, IsProbabilityMeasure (u i).P] [IsProbabilityMeasure v.P]
    (ho : Odd L) (hk : 0 < κ) (ha : 0 < α)
    (hw : PatchWeak (fun n => (u n).P) v.P) (hm : Moments κ α (fun n => (u n).P))
include ho hk ha hw hm

lemma charge_limit (hW : MarkLimit κ α D W W') :
    Tendsto (fun n => charge L (u n) D (W n)) atTop (𝓝 (charge L v D W')) := by
  simp only [charge]
  split
  · refine tendsto_finsetSum _ fun Y hy => ?_
    have hY : ∀ x ∈ Y, x.lev = 0 := ((mem_sm_iff ho.pos).mp hy).1.2
    obtain ⟨h₁,h₂⟩ := hW.2 Y hY
    exact (h₂.at_zero.enlarge hk ha (Subset.refl _) (by decide)).average hw hm hY h₁
  exact tendsto_const_nhds

theorem update_limit (ε : ℝ) (h : Factors κ α u v) (hc : Counters L u v)
    (ht : Factors κ α t a) (hj : Moves j j') (hb : ∀ᶠ n in atTop, Atomic D (j n) M)
    (hd : DataLimit p p') (hs : ∀ n Y, ¬ D ⊆ Y → (p n).2 Y = 0)
    (hg : ∀ X : Finset Blk, (∀ x ∈ X, x.lev = 0) → OnMark κ X (fun n => (p n).2 X)) :
    DataLimit (fun n => update L ε (u n) (t n) D (j n) (p n)) (update L ε v a D j' p') := by
  have hW : MarkLimit κ α D (fun n => (p n).2) p'.2 :=
    ⟨hs,fun X hx => ⟨hd.2 X,(hg X hx).shift hk ha⟩⟩
  have h₀ := charge_limit ho hk ha hw hm hW
  obtain ⟨hex,herr⟩ := source_bounds hk ha hb
  refine ⟨hd.1.add h₀,fun X r hr φ ψ hφ => ?_⟩
  have h₁ := apply_moves ho hk ha ε h hc hw hm hW (exponent_moves hj) hex X r hr hφ
  have h₂ := initial_moves ht L (nextRegion L D) X (loc_const 0) r hr hφ
  have h₃ := apply_moves ho hk ha ε h hc hw hm (unit_limit ho hk ha h D) (error_moves hj)
    herr X r hr hφ
  exact (h₁.sub ((h₀.comp hr).mul h₂)).add ((hd.1.comp hr).mul h₃)

end
end ConformalQFT.Lattice.Mesh.Quotient.Ordinary
