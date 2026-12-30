import ConformalQFT.TwistPassFluct

/-! The support of a nonzero marked factor contains the entire source
region. On disjoint polymers the source is therefore used at most once. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Ordinary
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5700
set_option Elab.async false

def MarkLimit (κ α : ℝ) (D : Finset Blk) (W : ℕ → Mark) (W' : Mark) :=
  (∀ n X, ¬ D ⊆ X → W n X = 0) ∧
  ∀ X : Finset Blk, (∀ x ∈ X, x.lev = 0) →
    Moves (fun n => W n X) (W' X) ∧ ShiftBound κ α X 2 (fun n => W n X)

variable {L : ℕ} {κ α : ℝ} {D : Finset Blk} {W : ℕ → Mark} {W' : Mark}
    {j : ℕ → Sm → ℂ} {j' : Sm → ℂ}
    {u : ℕ → Layer} {v : Layer}
    {r : ℕ → ℕ} {φ : ℕ → Sm} {ψ : Sm}

lemma MarkLimit.zero (κ α : ℝ) (D : Finset Blk) :
    MarkLimit κ α D (fun _ => 0) 0 :=
  ⟨fun _ _ _ => rfl,fun _ _ =>
    ⟨fun _ _ _ _ _ => tendsto_const_nhds,fun _ _ _ _ _ => Tame.zero ..⟩⟩

lemma unit_limit (ho : Odd L) (hk : 0 < κ) (ha : 0 < α) (h : Factors κ α u v) (D : Finset Blk) :
    MarkLimit κ α D (fun n => initial L (u n) D 0) (initial L v D 0) :=
  ⟨fun n => initial_support L (u n) D 0,fun X _ =>
    ⟨initial_moves h L D X (loc_const 0),unit_bound ho hk ha h D X⟩⟩

lemma inserted (hk : 0 < κ) (ha : 0 < α) (hw : MarkLimit κ α D W W')
    (hj : Moves j j') (hb : Tame κ α D 1 j)
    (hr : Tendsto r atTop atTop) (hφ : Loc φ ψ)
    (X : Finset Blk) (hx : ∀ x ∈ X, x.lev = 0) :
    NoiseLimit κ α X (fun n ζ => j (r n) ζ * W (r n) X (φ n + ζ))
      (fun ζ => j' ζ * W' X (ψ + ζ)) := by
  obtain ⟨hv,ht⟩ := hw.2 X hx
  constructor
  · intro s hs ζ η hζ
    exact (hj _ (hr.comp hs) hζ).mul (hv.shift hr hφ s hs hζ)
  by_cases hd : D ⊆ X
  · exact ((hb.comp hr).enlarge hk ha hd le_rfl).mul (ht r hr hφ)
  simp only [fun n => hw.1 n X hd,Pi.zero_apply,mul_zero]
  exact Tame.zero ..

lemma inserted_sum (hk : 0 < κ) (ha : 0 < α) (h : Factors κ α u v)
    (hw : MarkLimit κ α D W W') (hj : Moves j j') (hb : Tame κ α D 1 j)
    (hr : Tendsto r atTop atTop) (hφ : Loc φ ψ)
    (X : Finset Blk) (hx : ∀ x ∈ X, x.lev = 0) :
    NoiseLimit κ α X
      (fun n ζ => (u (r n)).K X (φ n + ζ) + j (r n) ζ * W (r n) X (φ n + ζ))
      (fun ζ => v.K X (ψ + ζ) + j' ζ * W' X (ψ + ζ)) :=
  NoiseLimit.add ⟨(h.1 X).1.shift hr hφ,
    ((h.1 X).2 r hr hφ).enlarge hk ha (Subset.refl _) (by decide)⟩
    (inserted hk ha hw hj hb hr hφ X hx)

lemma difference_moves (hk : 0 < κ) (ha : 0 < α) (h : Factors κ α u v)
    (hr : Tendsto r atTop atTop) (hφ : Loc φ ψ) (x : Blk) :
    NoiseLimit κ α {x}
      (fun n ζ => (u (r n)).V (φ n + ζ) x - (u (r n)).tilde (φ n) x)
      (fun ζ => v.V (ψ + ζ) x - v.tilde ψ x) := by
  simp only [sub_eq_add_neg]
  exact NoiseLimit.add ⟨(h.2.1 x).1.shift hr hφ,
    ((h.2.1 x).2 r hr hφ).enlarge hk ha (Subset.refl _) (by decide)⟩
    (NoiseLimit.neg_const hk ha _ (h.2.2 x r hr hφ))

end
end ConformalQFT.Lattice.Mesh.Quotient.Ordinary
