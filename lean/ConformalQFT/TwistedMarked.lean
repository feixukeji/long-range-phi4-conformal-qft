import ConformalQFT.TwistedProducts

/-! Common vacuum factor for the two integrands. The weight `j` may
include a source and a scalar normalization; it is applied exactly
once, on the distinguished member of a compatible family. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (Adj Z Marked inNoise Activities parent localRing reg Local Slice At HasPowers down)
open Cluster Polymer Extraction Reblock Ins
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
set_option Elab.async false
attribute [local irreducible] System.run meshPotential meshVacuum meshExtract
  Shell.covariance Shell.fluctuation Volume.lifted FSp.clos
local instance (priority := high) markEq (n : ℕ) : DecidableEq (Volume.Site n) :=
  Classical.typeDecidableEq _

variable {a L : ℕ} [NeZero a] [NeZero L] {γ : Measure Sm} {φ : Sm}
    {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    {S : System} [NeZero S.L] {g m : ℝ} {k : ℕ} {ha : Odd a}

def shell (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0) (S : System) (k : ℕ) (ha : Odd a) :=
  boxNoise hs S.F (power S.ε) ha S.odd k

instance prob_shell (S : System) (k : ℕ) (ha : Odd a) : IsProbabilityMeasure (shell hs S k ha) := by
  unfold shell; infer_instance

def vac (S : System) (g m : ℝ) (k a : ℕ) [NeZero a] := (slice S g m k a 0).total

lemma vac_ne (S : System) (g m : ℝ) (k a : ℕ) [NeZero a] : vac S g m k a ≠ 0 :=
  Slice.total_ne _

def background (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0) (S : System) [NeZero S.L] (g m : ℝ)
    (k : ℕ) (ha : Odd a) (φ : Sm) :=
  inNoise (L := S.L) S.ε φ (torus hs S g m k (ha.mul S.odd))

def insertNoise (L : ℕ) {a : ℕ} (ε : ℝ) (φ : Sm) (j : Sm → ℂ) (W : Activities (a*L)) :=
  fun X => j * inNoise (L := L) ε φ W X

def forward (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0) (S : System) [NeZero S.L] (g m : ℝ)
    (k : ℕ) (ha : Odd a) (j : Sm → ℂ) (W : Activities (a*S.L)) : Activities a :=
  fun X φ => (slice S g m k a φ).linear (shell hs S k ha) (background hs S g m k ha φ)
    (insertNoise S.L S.ε φ j W) X

omit [NeZero a] [NeZero L] in
lemma insert_at {W : Activities (a*L)} {i : Volume.Site (a*L)} (hw : At i W)
    (ε : ℝ) (φ : Sm) (j : Sm → ℂ) : At i (insertNoise L ε φ j W) := by
  intro X hx
  funext ζ
  simp only [insertNoise,Pi.mul_apply,inNoise,hw X hx,Pi.zero_apply,mul_zero]

lemma forward_at {W : Activities (a*S.L)} {i : Volume.Site (a*S.L)} (hw : At i W)
    (j : Sm → ℂ) : At (parent a S.L i) (forward hs S g m k ha j W) := by
  intro X hx
  funext ψ
  exact (slice S g m k a ψ).linear_at _ _ (insert_at hw _ _ j) X hx

lemma output {ha : Odd a} (S : System) [NeZero S.L] (g m : ℝ) (k : ℕ) (φ : Sm) :
    (slice S g m k a φ).output (shell hs S k ha) (background hs S g m k ha φ) =
      End.evalA (torus hs S g m (k+1) ha) φ := by
  rw [torus]; rfl

lemma mark_fine (k : ℕ) (ha : Odd a) (φ ζ : Sm) (j : Sm → ℂ) (W : Activities (a*S.L)) :
    j ζ * marked hs S g m k (ha.mul S.odd) W (down S.L S.ε φ + ζ) =
      Marked (slice S g m k a φ).fine (background hs S g m k ha φ)
        (insertNoise S.L S.ε φ j W) ζ := by
  rw [Volume.mark_eval]
  simp_rw [fine]
  simp only [marked,Marked,insertOne,Volume.atField,End.evalA,insertNoise,background,
    inNoise,Pi.mul_apply,mul_sum,mul_assoc]
  rfl

omit [NeZero S.L] in
lemma weights_real (ht : S.Tuned g m) (k a : ℕ) (φ : Sm) :
    weights S g m k a φ = End.weight (q := a) (depth S k)
      (S.run g m k).g.re (S.run g m k).m.re (C S k 0) φ := by
  have h := (ht k).1
  have hg : ((S.run g m k).g.re:ℂ) = (S.run g m k).g := Complex.ext rfl (by rw [Complex.ofReal_im,h.1])
  have hm : ((S.run g m k).m.re:ℂ) = (S.run g m k).m := Complex.ext rfl (by rw [Complex.ofReal_im,h.2.1])
  unfold weights End.weight
  rw [hg,hm]
  rfl

omit [NeZero S.L] [NeZero a] in
lemma p_bounded (ht : S.Tuned g m) (hg : (S.run g m k).g.re ∈ Set.Ioc (0:ℝ) 1)
    (hm : |(S.run g m k).m.re| ≤ (S.run g m k).g.re)
    (φ : Sm) (i : Volume.Site (a*S.L)) :
    ∃ c : ℝ, ∀ ζ, ‖(slice S g m k a φ).p i ζ‖ ≤ c := by
  let A := max 1 |C S k 0|
  let t := slice S g m k a φ
  refine ⟨Real.exp (End.cost A) + ‖t.v i‖,fun ζ => ?_⟩
  change ‖weights S g m k _ (down S.L S.ε φ+ζ) i - t.v i‖ ≤ _
  rw [weights_real ht]
  exact (norm_sub_le ..).trans (add_le_add_left
    (End.weight_bound (H := depth S k) S.odd.pow (le_max_left ..) hg.1 hg.2 hm (le_max_right ..) _ i) _)

variable (hl : 1 < S.L)
    (hE : Fluct (Adj (a := a)) (Pi.constRingHom Sm ℂ)
      (fun f => ∫ ζ, f ζ ∂shell hs S k ha) (fun f => Integrable f (shell hs S k ha)) (localRing S.L))
    (hu : (slice S g m k a φ).Admissible (shell hs S k ha) (background hs S g m k ha φ))
    (hc : (slice S g m k a φ).coarse = weights S g m (k+1) a φ)

include hl hE hu hc in
theorem gas_step :
    (∫ ζ, gas hs S g m k (ha.mul S.odd) (down S.L S.ε φ+ζ) ∂shell hs S k ha) =
      vac S g m k a * gas hs S g m (k+1) ha φ := by
  simp_rw [gas_fine hs S g m k ha]
  have h := step hl hE (slice_local S g m k φ) hu
  rw [total,hc,output] at h
  exact h

include hl hE hu hc in
theorem marked_step {i : Volume.Site (a*S.L)} {W : Activities (a*S.L)} {j : Sm → ℂ}
    (hw : At i W)
    (hv : (slice S g m k a φ).Admissible (shell hs S k ha)
      (background hs S g m k ha φ + insertNoise S.L S.ε φ j W)) :
    (∫ ζ, j ζ * marked hs S g m k (ha.mul S.odd) W (down S.L S.ε φ+ζ) ∂shell hs S k ha) =
      vac S g m k a * marked hs S g m (k+1) ha (forward hs S g m k ha j W) φ := by
  simp_rw [mark_fine hs k ha φ _ j W]
  have h := step_marked hl hE (slice_local S g m k φ) hu hv (insert_at hw _ _ j)
  rw [total,hc,output] at h
  exact h

end
end ConformalQFT.Lattice.Mesh.Quotient
