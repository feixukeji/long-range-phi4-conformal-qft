import ConformalQFT.TwistedIteration

/-! The scalar and mark recursion is an equality of integrals on the
twisted quotient, with no restriction on the diameter of the mark. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (Adj Z Marked inNoise Activities parent localRing reg Local Slice At HasPowers down Carries)
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6400
set_option Elab.async false
attribute [local irreducible] System.run meshPotential meshVacuum meshExtract
  Shell.covariance Shell.fluctuation Volume.lifted FSp.clos
local instance (priority := high) valueEq (n : ℕ) : DecidableEq (Volume.Site n) :=
  Classical.typeDecidableEq _

variable {a L : ℕ} [NeZero a] {φ : Sm} {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hK : ∀ t, K (-t) = K t)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Set.Ioi (0:ℝ), t * F t ^ 2) = 1)
    {ε κ c g m b : ℝ} (he : ε ∈ Set.Ioc (0:ℝ) (1/5)) (ha : Odd a) (ho : Odd L)
    (hl : 43 ≤ L) (hsize : 29 ≤ a)
    (hk : κ ∈ Set.Ioc 0 ((mesh_regulator hs hr hB hF hn (by decide : 2 ≤ 6) (by decide)).choose / 81))
    (hc : κ ∈ Set.Ioc 0 (potential_update hs hK hr hB hF hn 10 6 (by decide) (by decide) (by decide)).choose)
    (k : ℕ) (ht : (actual hs hn ho he κ c).Tuned g m) (hp : twistedField a φ)
    (hg : ((actual hs hn ho he κ c).run g m k).g.re ∈ Set.Ioc (0:ℝ) 1)
    (hm : |((actual hs hn ho he κ c).run g m k).m.re| ≤ ((actual hs hn ho he κ c).run g m k).g.re)

def controlled {a : ℕ} (κ : ℝ) (W : Activities a) :=
  Local W ∧ ∃ d ≥ (0:ℝ), End.size κ d W

include hl hsize hk hc ht hp hg hm in
theorem value_step (hb : 0 ≤ b) (hh : 0 < ((actual hs hn ho he κ c).stage g k).h)
    {D : Finset Blk} (hD : D.Nonempty) {j : Sm → ℝ} {M : ℝ} (hj : Atomic D j M) :
    let S := actual hs hn ho he κ c
    let _ : NeZero S.L := ⟨S.odd.pos.ne'⟩
    let U := torus hs S g m k (ha.mul S.odd)
    Local U → End.size κ b U →
    controlled (2*κ) (seed hs S g m k (ha.mul S.odd) D 0) →
    ∀ p : PairData (a*S.L), Carries p.2 D → controlled (2*κ) p.2 →
    (∫ ζ, value hs S g m k (ha.mul S.odd) j p (down S.L S.ε φ+ζ) ∂shell hs S k ha) =
      vac S g m k a * value hs S g m (k+1) ha (j ∘ down S.L S.ε)
        (transfer hs S g m k ha D j p) φ := by
  intro S _ U hloc hu hseed p hcar hcontrol
  let _ : NeZero L := ⟨ho.pos.ne'⟩
  have hem := box_fluct hs hB hF hn (power_interval he) ha ho hl k
  have ha₀ := gas_admissible hs hr hB hF hn he ha ho hl hsize hk k ht hp hg hm hb hloc hu
  have hi := integrable_slice hem ha₀
  refine integrate_value hs S g m k ha hj p φ ?_
    (integrate_gas hs hK hr hB hF hn he ha ho hl hsize hk hc k ht hp hg hm hb hh hloc hu) ?_
  · simp_rw [gas_fine hs S g m k ha]
    exact hi
  intro f W hf G
  obtain ⟨hga,hz⟩ := hj.shell_gaussian hs S k ha
  have hpow := source_powers hj hga hz
  have hh' : Carries W D ∧ controlled (2*κ) W ∧
      HasPowers (shell hs S k ha) (fun ζ => 1 + ‖f ζ‖) ∧
      ∀ Y, W Y ≠ 0 → f ∈ localRing S.L (Y.image (parent a S.L)) := by
    rcases hf with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨hcar,hcontrol,hpow.1,hj.localize S.odd hcar⟩
    have hcar' := seed_carries hs (S := S) (ha := ha.mul S.odd) (g := g) (m := m) (k := k) 0 D
    exact ⟨hcar',hseed,hpow.2,fun Y hy => Subring.sub_mem _
      (hj.localize S.odd hcar' Y hy) (Subring.one_mem _)⟩
  obtain ⟨hw,⟨hw',d,hd,hv⟩,hpow',hl'⟩ := hh'
  obtain ⟨y,hy⟩ := hD
  have hx := hw y hy
  have ha₁ := mark_admissible hs hr hB hF hn he ha ho hl hsize hk k ht hp hg hm
    hb hd hloc hu W hw' hv f hpow' hl'
  refine ⟨?_,integrate_mark hs hK hr hB hF hn he ha ho hl hsize hk hc k ht hp hg hm
    hb hd hh hloc hu W hw' hv f hpow' hl' _ hx⟩
  have eq : G = Z (slice S g m k a φ).fine
        (background hs S g m k ha φ + insertNoise S.L S.ε φ f W) -
      Z (slice S g m k a φ).fine (background hs S g m k ha φ) := by
    rw [Z,Z,Volume.gas_add Volume.adj_refl (fun _ _ => Volume.adj_symm) _ _ _
      (insert_at hx S.ε φ f),add_sub_cancel_left]
    exact funext fun ζ => mark_fine hs k ha φ ζ f W
  rw [eq]
  exact (integrable_slice hem ha₁).sub hi

end
end ConformalQFT.Lattice.Mesh.Quotient
