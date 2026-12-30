import ConformalQFT.BridgeAgreeSeed

/-! Scalar readout. After the source has reached the central block,
the sum is over the fixed small supports through that block. Each
summand is integrated on its own lifted parent region. -/
namespace ConformalQFT.Lattice.Bridge.Agree
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (Activities Level project block nextRegion)
open Mesh.Quotient (center)
open Mesh.Quotient.Ordinary (Reads InWindow charge observe_mark inside)
open private Mesh.Quotient.Ordinary.reduce_sum from ConformalQFT.TwistAgreeCharge
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
set_option Elab.async false

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
    (A : D.Dynamics P ε) (J : A.S.rg.Shell) {a : ℕ} {B Y : Finset Blk}
    {γ : Measure Sm} {U : Activities (a*P.L)} {W : Mesh.Quotient.Ordinary.Mark}

lemma charge_term [NeZero a] [NeZero P.L] (hg : GoodLaw A J a γ) (hy : Level Y)
    (hwin : InWindow a (nextRegion P.L Y) (nextRegion P.L Y)) (hw : Reads W) (hu : Same U W Y) :
    (∫ ζ, U (project (a*P.L) Y) ζ ∂γ) = ∫ ζ, W Y ζ ∂J.M.P := by
  obtain ⟨f,hf,he⟩ := hwin.chart
  refine copy_integral A J hg.1 hg.2.1 hf (g := U (project (a*P.L) Y)) (g' := W Y)
    ⟨fun ζ hz => hu ζ (by rwa [Nat.cast_mul]),?_⟩
  have h := observe_mark hw hy (Volume.liftedRegion P.L (project a (nextRegion P.L Y)) f)
    (fun b hb y hh => inside P.odd hf he (Finset.Subset.refl _) (y := DCutoff.euclid y)
      ⟨b,hb,cb_sub_cube hh⟩) 0
  simpa only [zero_add] using h

theorem charge_eq [NeZero a] [NeZero P.L] (y : A.S.rg.Point) (ha : 29 ≤ a)
    (hg : GoodLaw A J a γ) (hu : Placed U B) (hw : Reads W)
    (hwin : ∀ Y ∈ sm P.L (block 0 0), InWindow a (nextRegion P.L Y) (nextRegion P.L Y))
    (heq : ∀ Y ∈ sm P.L (block 0 0), Same U W Y) :
    (if B = center then projectValue (P := P) (a := a) γ U else 0) =
      charge P.L (layer A J y) B W := by
  unfold charge
  by_cases h : B = center
  swap
  · rw [if_neg h,if_neg h]
  subst B
  rw [if_pos rfl,if_pos rfl]
  have hN := ha.trans (Nat.le_mul_of_pos_right a P.odd.pos)
  refine (Mesh.Quotient.Ordinary.reduce_sum hN P.odd.pos γ hu.2 hu.1).trans ?_
  refine sum_congr rfl fun Y hy => ?_
  exact charge_term A J hg ((mem_sm_iff P.odd.pos).mp hy).1.2 (hwin Y hy) hw (heq Y hy)

end
end ConformalQFT.Lattice.Bridge.Agree
