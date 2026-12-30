import ConformalPhi4.WardHoleInterface
import ConformalPhi4.WardTransportSeries

/-! Joint choice of the transition, the bilinear merge and the
terminal maps, with constants independent of the two positions. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
namespace Frame
open Volume EndPoint
variable (F : Frame A g m C B) {j : E3 → ℝ} {a b d : ℝ}
  (Q : Change F k j b) (E : Operators A g m C B k y)
  (M : MergeMap A g m k j Δ₀ y a) {z : Blk} (hz : parentMark P.L y = z)
variable (I : EndPoint.Input A g m) (cuts : Cuts A g m)
  (hε : EndPoint.Small P ε) (hl : Limits A g m)
  {J : ℝ} (hJ : 4 ≤ J)
  (hd : d = 0 ∨ BlockGap (cover P.L {Δ₀}) (cover P.L {y}) d)
  (W : MergeMap A g m k j Δ₀ y (J * (2:ℝ)^(-d/2)))
variable {U : PairPlan P} (R : U.Ready D ε) (hs : U.src.Small ε)
  (hy : y.lev = 0) {t : ℝ} (hj : Ward1.BC j) (ht : mass j ≤ t)

include F I cuts hε hl R hs hy hj ht hd E in
theorem actual_holes :
    letI := Anchored.normedAdd (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
      (κ := P.κ) (y := Δ₀) P.odd.pos
    letI := Anchored.normedSpace (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
      (κ := P.κ) (y := Δ₀) P.odd.pos
    ∃ Q : Change F k j (sourceBound U.src t),
    ∃ G : Abstract.HolesAt (X := A.RealV) (Y := RealAt A y) (Z := RealAt A (parentMark P.L y))
      (F.layer I cuts k) (F.layer I cuts (k+1)) ε (max (U.cost t) 4)
      ((2:ℝ)^(-d/2)) (F.freeR k + Q.map) (other F.critical E rfl)
      (fun v => Anchored.size v.val) (fun v => A.combined v.val)
      (fun v => Anchored.size v.val) (readReal (A := A) (x := parentMark P.L y) g m (k+1)),
    (∀ u v, (G.joined u v).val.val = toFineLayer P.L (merge A g m k j u.val.val v.val.val)) ∧
    (∀ u v, G.next u v = (EndPoint.separate A g m (k+1) u.val v.val).re) ∧
    (∀ v, (G.restrict v).val = mask A (parentMark P.L y) {Δ₀} v.val) ∧
    (G.separate ↔ ¬ Tch P.L Δ₀ (parentMark P.L y)) := by
  let := Anchored.normedAdd (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
    (κ := P.κ) (y := Δ₀) P.odd.pos
  let := Anchored.normedSpace (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
    (κ := P.κ) (y := Δ₀) P.odd.pos
  let Q := (F.change R.source hs hj ht k).some
  let W := (PairPlan.Ready.operator (x := Δ₀) (y := y) (A := A) R F.critical rfl hy hj ht hd k).some
  refine ⟨Q,F.holesAt Q E rfl I cuts hε hl hd W,?_,?_,?_,?_⟩
  · exact join_formula W F.critical
  · intro u v; rfl
  · intro v; rfl
  · exact Iff.rfl

end Frame

open Volume

/-- An epsilon interval valid before the choice of either source or
anchor. The terminal limits are supplied by the volume comparison. -/
theorem joint_local_steps {K K₂ J : ℝ} (L : LocalSteps D P K K₂ J) (h₂ : 0 < K₂) :
    MarkInput D P J ∧ ∃ U : PairPlan P, ∀ᶠ ε in 𝓝[>] 0,
      U.Ready D ε ∧ U.src.Small ε ∧ EndPoint.Small P ε ∧ UnitsSmall P ε := by
  obtain ⟨U,hU⟩ := PairPlan.choose L h₂
  exact ⟨markInput L h₂,U,hU.and ((U.src.small_eventually).and
    ((EndPoint.small_eventually P).and (units_small P)))⟩

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
