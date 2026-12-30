import ConformalQFT.BridgeAgreeSupport
import ConformalQFT.BridgeAgreeLocal

/-! The unit insertion on a fixed window, first for a periodic shift
and then for the periodization of a confined ordinary shift. -/
namespace ConformalQFT.Lattice.Bridge.Agree
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (Activities project block Level)
open DCutoff (periodicSet)
open Mesh.Quotient.Ordinary (initial InWindow in_range)
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 6200
set_option Elab.async false
attribute [local instance high] siteEq
attribute [local irreducible] Volume.lifted BMS.finiteStep

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
    (A : D.Dynamics P ε) (J : A.S.rg.Shell) (y : A.S.rg.Point)
    {a : ℕ} [NeZero a] {B X : Finset Blk} {U : Activities a}

theorem seed_eq (hd : IsPoly P.L 0 B) (hw : InWindow a B X)
    (hs : Volume.Supported U) (he : Aligned A y J.D.cov.C U) {ψ : Sm} (hψ : ψ ∈ periodicSet a) :
    Same (seed A y (J.D.cov.C 0) U B ψ) (initial P.L (layer A J y) B ψ) X := by
  intro φ hp
  by_cases hx : IsPoly P.L 0 X ∧ B ⊆ X
  swap
  · have hz : seed A y (J.D.cov.C 0) U B ψ (project a X) = 0 := by
      by_contra hh
      have hu := seed_placed A y (J.D.cov.C 0) hs hd ψ
      exact hx (in_range hw hu.1 hu.2 P.odd.pos hh)
    rw [hz,initial,if_neg hx]
    rfl
  obtain ⟨r,hr,hB,hX⟩ := hw
  obtain ⟨p,hi,he',hres,hlift,hlev⟩ := Volume.window_repr hr
  have hsub := Volume.chart_contains a hX
  have ht (i) (hi : i ∈ project a X) (j) (hj : j ∈ project a X) :
      Tch P.L (p i) (p j) ↔ Volume.Adj i j :=
    (Volume.same_touch P.odd.pos (hlev _) (hlev _)).trans (hlift.adj_iff (hsub hi) (hsub hj)).symm
  have hφ : φ+ψ ∈ periodicSet a := fun x z => congrArg₂ (· + ·) (hp x z) (hψ x z)
  let V := layer A J y
  have hv (i) (_ : i ∈ project a X) :
      V.V (φ+ψ) (p i) = onSite A y (J.D.cov.C 0) (φ+ψ) i := by
    have e := Volume.bare_potential (by decide : 2 ≤ 6) (NeZero.pos a) hφ
      (A.S.rg.gbar + y.1) y.2.1 (J.D.cov.C 0) (p i)
    rw [input_g A y,input_m A y,show Volume.reduce a (p i).pos = i from hres i] at e
    exact e.symm
  have hk (Y) (hy : Y ⊆ project a X) :
      V.K (Y.image p) (φ+ψ) = Volume.atField U (φ+ψ) Y := by
    have e := he Y _ (hlift.mono (hy.trans hsub)) _ hφ
    rw [show block 0 ∘ (Blk.pos ∘ p) = p from funext fun i => Blk.ext (hlev i).symm rfl] at e
    exact e.symm
  have e := Volume.unit_image (K' := fun Y => V.K Y (φ+ψ)) hi ht
    (Volume.projection_subset a hx.2) hv hk
  rw [he' X hX,he' B hB] at e
  rw [initial,if_pos hx]
  exact e.symm

lemma seed_wrapped (hd : IsPoly P.L 0 B) (hx : Level X) (hw : InWindow a B X)
    (hy : A.S.rg.Adm (A.S.rg.input y)) (hs : Volume.Supported U)
    (he : Aligned A y J.D.cov.C U) {H : Sm} (hH : Volume.Confined B H)
    (ht : ∀ b ∈ X, ∀ z ∈ cb b, (wrapped hH a : E3 → ℝ) z = (H:E3 → ℝ) z) :
    Same (seed A y (J.D.cov.C 0) U B (wrapped hH a)) (initial P.L (layer A J y) B H) X := by
  have hp : wrapped hH a ∈ periodicSet a := by rw [wrap_eq]; exact Volume.wrap_periodic _
  intro φ hφ
  refine (seed_eq A J y hd hw hs he hp φ hφ).trans ?_
  have e := (read_seed A J y hy B 0).eq hx (φ := φ + wrapped hH a) (ψ := φ+H)
    (fun b hb z hz => congrArg ((φ:E3 → ℝ) z + ·) (ht b hb z hz))
  simpa only [initial,add_zero] using e

end
end ConformalQFT.Lattice.Bridge.Agree
