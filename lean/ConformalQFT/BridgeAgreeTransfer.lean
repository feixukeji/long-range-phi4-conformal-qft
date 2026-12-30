import ConformalQFT.BridgeAgreeForward
import ConformalQFT.BridgeAgreeCharge

/-! Comparison of one transfer along a path. The background of the
subtracted unit is that of the next layer, including at a switch of
covariance. The scalar charge is taken with the current shell. -/
namespace ConformalQFT.Lattice.Bridge.Agree
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (nextRegion)
open Mesh.Quotient (PairData)
open Mesh.Quotient.Ordinary (Reads initial needed Room)
open FluctuationLaw (smearSource)
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6500
set_option Elab.async false
attribute [local instance high] siteEq
attribute [local irreducible] Volume.lifted BMS.finiteStep Volume.Slice.output
  update forward seed projectValue Mesh.Quotient.Ordinary.initial Mesh.Quotient.Ordinary.applyMark

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
    (A : D.Dynamics P ε) [NeZero P.L] {a : ℕ} [NeZero a] {B X : Finset Blk}
    {J : ℕ → A.S.rg.Shell} {x : ℕ → A.S.rg.Point} {K : ℕ → Family} {i : ℕ}

theorem transfer_eq (hv : Available P ε) (ha : 29 ≤ a) (h : Path A J x K (i+1))
    (hd : IsPoly P.L 0 B) (hr : Room a P.L B X) {j : E3 → ℝ} (hj : Volume.Located B j)
    (p : PairData (a*P.L)) (q : Mesh.Quotient.Ordinary.Data)
    (hp : Placed p.2 B) (hw : Reads q.2)
    (heq : ∀ Y ∈ needed P.L X, p.1 = q.1 ∧ Same p.2 q.2 Y) :
    let p' := transfer A (J i) (x i) (law A (J i) a) (K i (a*P.L)) B (smearSource j) p
    let q' := Mesh.Quotient.Ordinary.update P.L ε (layers A J x i) (layers A J x (i+1))
      B (smearSource j) q
    p'.1 = q'.1 ∧ Same p'.2 q'.2 X := by
  have hy := adm A (prev A h)
  have ha' := ha.trans (Nat.le_mul_of_pos_right a P.odd.pos)
  obtain ⟨hK,hk⟩ := (h.1 i (by omega)).2 (a*P.L) ha'
  obtain ⟨hK',hk'⟩ := (h.1 (i+1) le_rfl).2 a ha
  have hg := law_good A (J i) hv (by omega : 3 ≤ a)
  have he₁ := (heq ∅ (mem_union_left _ (mem_powerset.mpr (empty_subset _)))).1
  have he₂ := charge_eq A (J i) (x i) ha hg hp hw hr.2.2
    (fun Y hY => (heq Y (mem_union_right _ hY)).2)
  have hW : Descends P.L p.2 q.2 X :=
    fun Y hY => (heq Y (mem_union_left _ (mem_powerset.mpr hY))).2
  have hmain := forward_eq A (J i) (x i) ha hy hg hk hK.2.1 hr.1 (exp_local hj) hw hW hp
  let U := seed A (x i) ((J i).D.cov.C 0) (K i (a*P.L)) B 0
  let V := initial P.L (layers A J x i) B 0
  have hseed : Descends P.L U V X :=
    fun Y hY => seed_eq A (J i) (x i) hd (hr.2.1 Y hY) hK.2.1 hk (Volume.periodic_zero _)
  have hu : Placed U B := seed_placed A _ _ hK.2.1 hd _
  have herr := forward_eq A (J i) (x i) ha hy hg hk hK.2.1 hr.1 (error_local hj)
    (read_seed A (J i) (x i) hy B 0) hseed hu
  have hd' : IsPoly P.L 0 (nextRegion P.L B) :=
    isPoly_blockAtLayer P.odd.pos (Volume.cover_poly P.odd hd)
  have hunit := seed_eq A (J (i+1)) (x (i+1)) hd' hr.1 hK'.2.1 hk' (Volume.periodic_zero _)
  dsimp only [transfer]
  rw [next_seed A h]
  refine ⟨congrArg₂ (· + ·) he₁ he₂,fun φ hφ => ?_⟩
  exact congrArg₂ (· + ·)
    (congrArg₂ (· - ·) (hmain φ hφ) (congrArg₂ (· * ·) he₂ (hunit φ hφ)))
    (congrArg₂ (· * ·) he₁ (herr φ hφ))

end
end ConformalQFT.Lattice.Bridge.Agree
