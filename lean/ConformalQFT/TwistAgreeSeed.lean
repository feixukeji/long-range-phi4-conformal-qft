import ConformalQFT.TwistAgreeWindow

/-! The initial mark, with a prescribed translation. After lifting the
unit sum, locality permits replacement of the signed periodization on
the fixed blocks alone. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Ordinary
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (Level Lift project block reduce parent upper lower Carries Supported Activities)
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 6500
set_option Elab.async false
attribute [local instance high] agreeEq
attribute [local irreducible] System.run meshPotential Shell.covariance Shell.fluctuation Volume.lifted

variable {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Set.Ioi (0:ℝ), t * F t ^ 2) = 1)
    {L : ℕ} (ho : Odd L) (hl : 43 ≤ L)
    {D X : Finset Blk} {a : ℕ} [NeZero a] (ha : Odd a) (hsize : 29 ≤ a)
    {ε κ c g m : ℝ} (he : ε ∈ Set.Ioc (0:ℝ) (1/5))

include hB hF hl hsize in
lemma seed_eq (hd : IsPoly L 0 D) (hw : InWindow a D X) (k : ℕ)
    {ψ φ : Sm} (hψ : twistedField a ψ) (hp : twistedField a φ) :
    let S := actual hs hn ho he κ c
    let _ : NeZero S.L := ⟨S.odd.pos.ne'⟩
    S.Tuned g m → seed hs S g m k ha D ψ (project a X) φ =
      initial L (layer S g m k) D ψ X φ := by
  intro S inst h
  have hL : 1 < S.L := by change 1 < L; omega
  by_cases hx : IsPoly L 0 X ∧ D ⊆ X
  swap
  · have hz : seed hs S g m k ha D ψ (project a X) = 0 := by
      by_contra hh
      exact hx (in_range hw (seed_carries hs ψ D) (seed_supported hs hL hd ψ) ho.pos hh)
    rw [hz,initial,if_neg hx]
    rfl
  obtain ⟨r,hr,hD,hX⟩ := hw
  obtain ⟨p,hi,he',hres,hlift,hlev⟩ := Volume.window_repr hr
  have hsub := Volume.chart_contains a hX
  have ht (i) (hi : i ∈ project a X) (j) (hj : j ∈ project a X) :
      Tch L (p i) (p j) ↔ Volume.Adj i j :=
    (Volume.same_touch ho.pos (hlev _) (hlev _)).trans (hlift.adj_iff (hsub hi) (hsub hj)).symm
  have hφ := add_twisted hp hψ
  let U := layer S g m k
  have hv (i) (_ : i ∈ project a X) :
      U.V (φ+ψ) (p i) = weights S g m k a (φ+ψ) i := by
    have e := weight_eq (H := depth S k) S.odd.pow hφ (S.run g m k).g (S.run g m k).m
      (C S k 0) (p i)
    rw [hres] at e
    exact e.symm
  have hk (Y) (hy : Y ⊆ project a X) :
      U.K (Y.image p) (φ+ψ) = End.evalA (torus hs S g m k ha) (φ+ψ) Y := by
    have e := torus_eq hs ha hB hF hn he ho hl hsize k (hlift.mono (hy.trans hsub)) hφ h
    rw [show block 0 ∘ (Blk.pos ∘ p) = p from funext fun i => Blk.ext (hlev i).symm rfl] at e
    exact e.symm
  have e := Volume.unit_image (K' := fun Y => U.K Y (φ+ψ)) hi ht
    (Volume.projection_subset a hx.2) hv hk
  rw [he' X hX,he' D hD] at e
  rw [initial,if_pos hx]
  exact e.symm

lemma read_translation {S : System} (h : S.Tuned g m) (k : ℕ) (hx : Level X)
    {ψ H : Sm} (hh : ∀ b ∈ X, ∀ y ∈ Flow.FC.cube b.pos, (ψ:E3 → ℝ) y = (H:E3 → ℝ) y)
    (φ : Sm) :
    initial S.L (layer S g m k) D ψ X φ = initial S.L (layer S g m k) D H X φ := by
  have e := (read_initial h k D 0).eq hx (φ := φ+ψ) (ψ := φ+H)
    (fun l hl y hy => congrArg ((φ:E3 → ℝ) y + ·) (hh l hl y (cb_sub_cube hy)))
  simpa only [initial,add_zero] using e

end
end ConformalQFT.Lattice.Mesh.Quotient.Ordinary
