import ConformalQFT.TwistedUnfold
import ConformalQFT.TwistedCoarse

/-! Torus recursion at variable period. All nonwinding activities agree
exactly with the infinite-volume orbit, even for lifts meeting a seam. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (Adj Lift reduce rep parent localRing Pol Slice upper lower project block down reduce_rep
  offset small_prod small inNoise Activities Supported)
open scoped SchwartzMap Real FourierTransform ENNReal
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
set_option Elab.async false
attribute [local irreducible] Mesh.sites System.run meshPotential meshVacuum meshExtract
  Shell.covariance Shell.fluctuation Volume.lifted FSp.clos
local instance (priority := high) orbitEq (n : ℕ) : DecidableEq (Volume.Site n) :=
  Classical.typeDecidableEq _

variable {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    {a L : ℕ} [NeZero a] (ha : Odd a) {g m : ℝ}

def torus (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0) (S : System) [NeZero S.L] (g m : ℝ) :
    ℕ → {a : ℕ} → [NeZero a] → Odd a → Activities a
  | 0, _, _, _ => 0
  | k+1, a, _, ha => fun X φ =>
      (slice S g m k a φ).output (boxNoise hs S.F (power S.ε) ha S.odd k)
        (inNoise (L := S.L) S.ε φ (torus hs S g m k (ha.mul S.odd))) X

theorem torus_supported (S : System) [NeZero S.L] (hL : 1 < S.L) (g m : ℝ) (k : ℕ) :
    Supported (torus hs S g m k ha) := by
  induction k generalizing a with
  | zero => intro X _; rw [torus]; rfl
  | succ k ih =>
    intro X hx
    funext φ
    rw [torus]
    refine Slice.output_supported _ _ hL ?_ X hx
    intro Y hy
    funext ζ
    rw [inNoise,ih (ha.mul S.odd) Y hy]
    rfl

variable (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Set.Ioi (0:ℝ), t * F t ^ 2) = 1)
    {ε κ c : ℝ} (he : ε ∈ Set.Ioc (0:ℝ) (1/5)) (ho : Odd L)
    (hl : 43 ≤ L) (hsize : 29 ≤ a)
    {X : Finset (Volume.Site a)} {f : Volume.Site a → Volume.Grid} {φ : Sm}

include hB hF hl hsize in
theorem torus_eq (k : ℕ) (hx : Lift X f) (hp : twistedField a φ) :
    let S := actual hs hn ho he κ c
    let _ : NeZero S.L := ⟨S.odd.pos.ne'⟩
    S.Tuned g m → torus hs S g m k ha X φ =
      evalBulk S g m k (X.image (block 0 ∘ f)) φ := by
  intro S hS h
  let _ : NeZero L := ⟨ho.pos.ne'⟩
  have hL : 1 < S.L := by change 1 < L; omega
  induction k generalizing a X f φ with
  | zero => rw [torus,bare_zero]; rfl
  | succ k ih =>
    by_cases hc : Cluster.Conn Adj X
    swap
    · have hn' : ¬ IsPoly S.L 0 (X.image (block 0 ∘ f)) := by
        intro hpoly
        have heq := hx.project_blocks 0
        exact hc (heq ▸ Volume.projected_conn S.odd.pos hpoly)
      rw [torus_supported hs ha S hL g m _ X hc,evalBulk,bulk_supported h _ _ hn']
      rfl
    have ht (z : Site) : MeasurePreserving (shiftSmooth (offset z)) (S.P k) (S.P k) :=
      noise_shift hs hn (power_interval he) (by exact_mod_cast ho.pos : (1:ℝ) ≤ L) k z
    let U := torus hs S g m k (ha.mul S.odd)
    have hm : ∀ Y, Y.image (parent a S.L) ⊆ X → ∀ ψ, twistedField (↑(a*S.L):ℝ) ψ →
        U Y ψ = evalBulk S g m k (Y.image (lower S.L f)) ψ := by
      intro Y hy ψ hψ
      have hsub : Y ⊆ Volume.children S.L X := fun y hY =>
        Volume.mem_child_chart.mpr (hy (mem_image_of_mem _ hY))
      exact ih (ha.mul S.odd) (hsize.trans (Nat.le_mul_of_pos_right _ S.odd.pos))
        ((hx.children (by omega) S.odd hL).mono hsub) hψ
    have hr (Y) : Regular (bulk S g m k Y) := bulk_regular hs hB hF hn he ho k Y h
    have hK := copy_k hp hm hr
    have hP := fun i hi => copy_p (S := S) g m k hx hp i hi
    have hb := block_formula (L := L) (t := slice S g m k a φ)
      (U := inNoise (L := S.L) S.ε φ U) hs hB hF hn (power_interval he) ha ho hl hsize hx k
      (wholeK S g m k φ) (wholeP S g m k φ) hK hP
    rw [torus,bulk_update S g m k (hx.polymer hc S.odd.pos 0),image_image]
    exact hb.trans (block_path k hsize ht h hp (hx.polymer hc S.odd.pos 1))

end
end ConformalQFT.Lattice.Mesh.Quotient
