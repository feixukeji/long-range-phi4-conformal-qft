import ConformalQFT.TwistRootClosure
import ConformalQFT.TwistRootBulk
import ConformalQFT.TwistRootUniform

/-! Combine the lift theorem on short sets and the covering estimate
on the whole quotient. The induction goes from period `a*L` to `a`. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (Pol RootBound latticeBase fibreLoss diskRate)
open scoped SchwartzMap Real FourierTransform ENNReal
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 5800
set_option Elab.async false
attribute [local irreducible] Dg Volume.fibreLoss System.run Shell.covariance Shell.fluctuation
  FSp.clos meshPotential Volume.lifted

variable {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    {A D P r G ε κ c g m : ℝ} {L : ℕ}

include hB hF in
theorem torus_short (ho : Odd L) (hl : 180 ≤ L) (he : ε ∈ Ioc (0:ℝ) (1/5))
    (hA : 0 < A) (hD : 0 < D) (k : ℕ) {a : ℕ} [NeZero a] (ha : Odd a) (hsize : 29 ≤ a) :
    let S := actual hs hn ho he κ c
    let _ : NeZero S.L := ⟨S.odd.pos.ne'⟩
    let s := S.stage g k
    let U := torus hs S g m k ha
    S.Tuned g m → s.Range G → inStage S g m k A →
    s.fld (bulk S g m k) ≤ ENNReal.ofReal (D*s.x^(1/2:ℝ)) →
    s.origin (bulk S g m k) ≤ ENNReal.ofReal (D*s.x^2) →
    ∀ i, shortSum S.L (jetCost s.h κ U) i ≤ D*s.x^(1/2:ℝ) ∧
      shortSum S.L (starCost s.t U) i ≤ D*s.x^2 ∧
      tailSum S.L (jetCost s.h κ U) i ≤ A*s.x^(3/4-ηB) := by
  intro S _ s U hu hR hbox hb hz i
  have hx : 0 < s.x := hR.2.2.2.2.2.2.2.1
  have hm (Y) : Regular (bulk S g m k Y) := bulk_regular hs hB hF hn he ho k Y hu
  refine short_bounds (U := U) (S := S) (κ := κ) hR.hpos hR.tpos hm ?_
    (by positivity) (by positivity) (by positivity) hb hz hbox.2.2.2.2.1 i
  intro Y f hy φ hφ
  exact torus_eq hs ha hB hF hn he ho (by omega) hsize k hy hφ hu

theorem orbit_roots (S : System) [NeZero S.L] (hl : 180 ≤ S.L) (hA : 0 < A)
    (hD : 0 < D) (hP : 0 < P) (hG : ∀ k, (S.stage g k).Range G)
    (hc : ∀ k, scales S g k A) (hr : ∀ k, Ready S.L A D P r (S.stage g k).x)
    (hshort : ∀ k, ∀ {a : ℕ} [NeZero a] (ha : Odd a), 29 ≤ a →
      let s := S.stage g k
      let U := torus hs S g m k ha
      ∀ i, shortSum S.L (jetCost s.h κ U) i ≤ D*s.x^(1/2:ℝ) ∧
        shortSum S.L (starCost s.t U) i ≤ D*s.x^2 ∧
        tailSum S.L (jetCost s.h κ U) i ≤ A*s.x^(3/4-ηB))
    (hstep : ∀ k, ∀ {a : ℕ} [NeZero a] (ha : Odd a), 29 ≤ a →
      let s := S.stage g k
      let U := torus hs S g m k (ha.mul S.odd)
      ∀ u : Pol (a*S.L) ℝ, (∀ Y, JetBd s.h κ Y (U Y) (u Y)) → (∀ Y, 0 ≤ u Y) →
      ∀ X, JetBd s.h κ X (torus hs S g m (k+1) ha X)
        (Volume.stepCost a S.L (fibreLoss S.L) (P*s.x^(1/4:ℝ)) (diskRate (r*s.x⁻¹)) u X)) :
    ∀ k : ℕ, ∀ {a : ℕ} [NeZero a] (ha : Odd a), 29 ≤ a →
    let s := S.stage g k
    let C := D + ((S.L:ℝ)^5)^28
    Roots S.L s.h s.t κ (torus hs S g m k ha) (C*s.x^(1/2:ℝ)) (C*s.x^2) := by
  have hL : 1 < S.L := by omega
  have hall (k : ℕ) {a : ℕ} [NeZero a] (ha : Odd a) (hsize : 29 ≤ a) :
      let s := S.stage g k
      let U := torus hs S g m k ha
      (∀ X, JetBd s.h κ X (U X) (jetCost s.h κ U X) ∧ hCost s.h κ X (U X) ≠ ⊤) ∧
      RootBound (latticeBase s.x) (jetCost s.h κ U) (1/54) := by
    induction k generalizing a with
    | zero =>
      rw [torus]
      exact empty_roots a _ _ _
    | succ k ih =>
      let s := S.stage g k
      let U := torus hs S g m k (ha.mul S.odd)
      let u := jetCost s.h κ U
      have hsize' := hsize.trans (Nat.le_mul_of_pos_right a S.odd.pos)
      obtain ⟨hj,hw⟩ := ih (ha.mul S.odd) hsize'
      have hm := hshort k (ha.mul S.odd) hsize'
      have hsupp := jet_supported (torus_supported hs (ha.mul S.odd) S hL g m k) s.h κ
      have hb := step_majorant hsize S.odd hl (hc k).2.2.1 hA hD hP (hr k) hsupp hw
        (fun i => (hm i).1) (fun i => (hm i).2.2)
      have he := hstep k ha hsize u (fun X => (hj X).1) hw.nonneg
      rw [S.successor g k]
      exact change_weight (hG k) hb he
  intro k a _ ha hsize s C
  obtain ⟨hj,hb⟩ := hall k ha hsize
  have hm := hshort k ha hsize
  exact finish_roots hsize (hc k).2.2.1 (reference_le (hc k)) (hr k).2.2.2
    (torus_local S g m k hs ha) (torus_supported hs ha S hL g m k) hj hb
    (fun i => (hm i).1) (fun i => (hm i).2.1)

end
end ConformalQFT.Lattice.Mesh.Quotient
