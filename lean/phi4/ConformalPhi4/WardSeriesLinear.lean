import ConformalPhi4.WardSeriesPath
import ConformalPhi4.WardHoleFamily

/-! Moving the second anchor and applying the remaining pair
integrations gives the bilinear map used by the contact calculation. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
namespace Frame
open EndPoint
variable (F : Frame A g m C B) {n i : ℕ}
variable (I : EndPoint.Input A g m) (cuts : Cuts A g m) (h : Normalized A g m)
  (room : Room P B ε)
open Initial Volume 
open scoped SchwartzMap
variable {j : E3 → ℝ} {U : PairPlan P} (hu : U.Ready D ε) (hs : U.src.Small ε)
  {T K : ℝ} (hT : 0 ≤ T)
  (hK : runPrice P (sourceBound U.src T) T ≤ K)
open BoxStep
variable {l : ℕ} {K₀ K₂ : ℝ} (ops : LinearSteps A g m K₀ K₂ C B)
  (hj : Ward1.BC j) (ht : mass j ≤ T)
  (hε : EndPoint.Small P ε) (hl : Limits A g m) (hy : y.lev = 0)

lemma next_bound (A : D.Dynamics P ε) (ht : mass j ≤ T) :
    mass (nextSource P.L (scalingDimension ε) j) ≤ T := by
  rw [scale_mass (zero_lt_one.trans P.L1)]
  have hm : 0 ≤ mass j := integral_nonneg fun _ => abs_nonneg _
  exact (mul_le_of_le_one_left hm (shell_bounds A).2.le).trans ht

include F I hu hs hT ops hj ht hε hl hy in
theorem pair_linear (n l : ℕ) :
    ∃ W : A.RealV →ₗ[ℝ] RealAt A y →ₗ[ℝ] ℝ, ∀ u v,
      W u v = (pairRead A g m n l j u.val.val v.val.val).re := by
  let := Anchored.normedAdd (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
    (κ := P.κ) (y := Δ₀) P.odd.pos
  let := Anchored.normedSpace (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
    (κ := P.κ) (y := Δ₀) P.odd.pos
  induction l generalizing n j y with
  | zero =>
    refine ⟨EndPoint.next F.critical hε hl rfl hy n,fun u v => ?_⟩
    rw [pairRead,endpointPair_eq]
    rfl
  | succ l ih =>
    have hj' := nextSource_BC (zero_lt_one.trans P.L1) (scalingDimension ε) hj
    have ht' := next_bound A ht
    obtain ⟨W,hw⟩ := ih (y := parentMark P.L y) hj' ht' rfl (n+1)
    obtain ⟨R,hR⟩ := F.remaining I hu hs hT hj' ht' (n+1) l
    obtain ⟨E,_⟩ := ops.maps n y
    obtain ⟨Q⟩ := F.change hu.source hs hj ht n
    obtain ⟨M⟩ := hu.operator F.critical (x := Δ₀) rfl hy hj ht (Or.inl rfl) n
    refine ⟨Abstract.liftedPair (X := A.RealV) (Y := RealAt A y)
      (Z := RealAt A (parentMark P.L y)) (F.freeR n + Q.map) (other F.critical E rfl) W
      (joinReal F.critical M) R,fun u v => ?_⟩
    change W (F.freeR n u + Q.map u) (other F.critical E rfl v) + R (joinReal F.critical M u v) = _
    exact (congrArg₂ (· + ·) (hw (F.freeR n u + Q.map u) (other F.critical E rfl v))
      (hR (joinReal F.critical M u v))).trans (F.pair_successor Q E M l u v).symm

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
