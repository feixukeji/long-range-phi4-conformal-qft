import ConformalQFT.TwistPassInsert
import ConformalPhi4.Volume.StepCongr

/-! Passing through extraction at one prescribed support. We restrict
the counterterm to blocks actually tested by the finite formula. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Ordinary
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (down nextRegion)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option Elab.async false
attribute [local irreducible] BMS.finiteStep

def Counters (L : ℕ) (u : ℕ → Layer) (v : Layer) :=
  (∀ Z, IsPoly L 1 Z → ∀ W ∈ SmA L (nb Z), ∀ x ∈ Z,
    Moves (fun n φ => (u n).F φ W x) (fun φ => v.F φ W x)) ∧
  ∀ x, Tendsto (fun n => (u n).E x) atTop (𝓝 (v.E x))

variable {L : ℕ} {κ α ε : ℝ} {D X Z : Finset Blk} {W : ℕ → Mark} {W' : Mark}
    {j : ℕ → Sm → ℂ} {j' : Sm → ℂ} {u : ℕ → Layer} {v : Layer}

lemma cut_counter (ho : Odd L) (hz : IsPoly L 1 Z) (P : Measure Sm) (b : Blk → ℂ)
    (K : Mark) (p : Blk → Sm → ℂ) (F : Finset Blk → Blk → ℂ) (E : Blk → ℂ) :
    BMS.finiteStep L P (nb Z) b K p F E Z =
      BMS.finiteStep L P (nb Z) b K p (fun Y x => if x ∈ Z then F Y x else 0) E Z :=
  Volume.finiteStep_congr ho hz.2 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ hx _ _ => (if_pos hx).symm) (fun _ _ => rfl)

variable [∀ i, IsProbabilityMeasure (u i).P] [IsProbabilityMeasure v.P]
    (ho : Odd L) (hk : 0 < κ) (ha : 0 < α) (ε : ℝ)
    (h : Factors κ α u v) (hc : Counters L u v)
    (hw : PatchWeak (fun n => (u n).P) v.P) (hm : Moments κ α (fun n => (u n).P))
    (hW : MarkLimit κ α D W W') (hj : Moves j j') (hb : Tame κ α D 1 j)
include ho hk ha h hc hw hm hW hj hb

theorem corner_moves (hx : IsPoly L 0 X) :
    Moves (fun n => corner L ε (u n) (j n) (W n) X) (corner L ε v j' W' X) := by
  intro r hr φ ψ hφ
  let Z := X.image (blockAtLayer 1)
  have hz : IsPoly L 1 Z := isPoly_blockAtLayer ho.pos hx
  have hd := hφ.down ho ε
  have hv (x) := h.2.2 x r hr hd
  have h₁ := inserted_sum hk ha h hW hj hb hr hd
  have h₂ := difference_moves hk ha h hr hd
  have h₃ := fluct_moves h₁ (fun x _ => h₂ x) ho (hw.comp hr) (hm.comp r)
    hv (kids_level ho (i := 0) (nb_lev hz.2))
  have h₄ (Y) (hy : Y ∈ SmA L (nb Z)) (x : Blk) :
      Tendsto (fun i => if x ∈ Z then (u (r i)).F (φ i) Y x else 0) atTop
        (𝓝 (if x ∈ Z then v.F ψ Y x else 0)) := by
    by_cases hx' : x ∈ Z
    · simp only [if_pos hx']; exact hc.1 Z hz Y hy x hx' r hr hφ
    simp only [if_neg hx']; exact tendsto_const_nhds
  have ht := finite_limit L (nb Z) Z hv h₃ h₄ (fun x _ => (hc.2 x).comp hr)
  unfold corner
  dsimp only
  rw [cut_counter ho hz (P := v.P)]
  exact ht.congr fun i => (cut_counter ho hz (u (r i)).P _ _ _ _ _).symm

theorem apply_moves (X : Finset Blk) :
    Moves (fun n => applyMark L ε (u n) D (j n) (W n) X)
      (applyMark L ε v D j' W' X) := by
  intro r hr φ ψ hφ
  simp only [applyMark]
  split
  next hx =>
    have h₁ := corner_moves ho hk ha ε h hc hw hm hW hj hb hx.1
    have h₂ := corner_moves ho hk ha ε h hc hw hm (MarkLimit.zero κ α D)
      (j := fun _ => 0) (j' := 0) (fun _ _ _ _ _ => tendsto_const_nhds) (Tame.zero ..) hx.1
    exact (h₁ r hr hφ).sub (h₂ r hr hφ)
  exact tendsto_const_nhds

end
end ConformalQFT.Lattice.Mesh.Quotient.Ordinary
