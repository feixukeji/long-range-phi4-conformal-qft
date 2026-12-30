import ConformalPhi4.WardTransport

/-! Successive transports with a common source budget. Each step of
the resulting projection uses the prescribed one-mark corner. -/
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
variable (F : Frame A g m C B) (I : EndPoint.Input A g m) (cuts : Cuts A g m)
open Volume
variable {S : SourcePlan P} (R : S.Ready D ε) (hS : S.Small ε)
  (hc : SmallScalar P B ε) {t : ℝ}
  (j : ℕ → E3 → ℝ) (hj : ∀ i, Ward1.BC (j i))
  (ht : ∀ i, mass (j i) = t * Abstract.shell P.L (scalingDimension ε)^i)

include R hS hj ht in
lemma changes (n : ℕ) : ∀ i, Nonempty (Change F (n+i) (j i) (sourceBound S t)) := by
  intro i
  have hd : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith [A.S.small.range.2]
  have hh : Abstract.shell P.L (scalingDimension ε)^i ≤ 1 :=
    pow_le_one₀ (by unfold Abstract.shell; positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos P.L1.le (neg_nonpos.mpr hd))
  have hn : 0 ≤ t := by
    have h : 0 ≤ mass (j 0) := integral_nonneg fun _ => abs_nonneg _
    simpa only [ht,pow_zero,mul_one] using h
  exact F.change R hS (hj i) ((ht i).trans_le (mul_le_of_le_one_right hn hh)) (n+i)

include F I cuts R hS hj ht in
theorem actual_step (n i : ℕ) :
    letI := Anchored.normedAdd (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
      (κ := P.κ) (y := Δ₀) P.odd.pos
    letI := Anchored.normedSpace (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
      (κ := P.κ) (y := Δ₀) P.odd.pos
    ∃ T : Abstract.Transport (F.layer I cuts (n+i)) (F.layer I cuts (n+(i+1)))
      (mainPrice P.K₀) (errorPrice P B) (sourceBound S t) ε
      (t * Abstract.shell P.L (scalingDimension ε)^i),
      T.free = F.freeR (n+i) ∧ ∀ v, (T.free v + T.change v).val.val =
        toFineLayer P.L (oneMark A g m (n+i) (j i) v.val.val) := by
  let := Anchored.normedAdd (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
    (κ := P.κ) (y := Δ₀) P.odd.pos
  let := Anchored.normedSpace (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
    (κ := P.κ) (y := Δ₀) P.odd.pos
  obtain ⟨Q⟩ := F.changes R hS j hj ht n i
  rw [← ht i]
  exact ⟨F.transport I cuts _ Q,rfl,Q.formula⟩

include F I cuts R hS hc hj ht in
theorem actual_projection (n : ℕ) (c₀ : ℝ) (w₀ : A.RealV) :
    letI := Anchored.normedAdd (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
      (κ := P.κ) (y := Δ₀) P.odd.pos
    letI := Anchored.normedSpace (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
      (κ := P.κ) (y := Δ₀) P.odd.pos
    ∃ U : Abstract.Projection A.RealV (mainPrice P.K₀) (errorPrice P B) (sourceBound S t) ε
      t (Abstract.shell P.L (scalingDimension ε)) (Abstract.rate P.L (scalingDimension ε))
      ((P.L:ℝ)^5 * (2+2^8*2)),
      U.c 0 = c₀ ∧ U.w 0 = w₀ ∧
      (∀ i, U.layer i = F.layer I cuts (n+i)) ∧
      (∀ i, (U.step i).free = F.freeR (n+i)) ∧
      (∀ i v, ((U.step i).free v + (U.step i).change v).val.val =
        toFineLayer P.L (oneMark A g m (n+i) (j i) v.val.val)) := by
  let := Anchored.normedAdd (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
    (κ := P.κ) (y := Δ₀) P.odd.pos
  let := Anchored.normedSpace (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
    (κ := P.κ) (y := Δ₀) P.odd.pos
  choose T hT hstep using F.actual_step I cuts R hS j hj ht n
  exact ⟨F.projection hc n (K := mainPrice P.K₀) (S := sourceBound S t) (T := t)
    (errorPrice_ge P B) (fun i => F.layer I cuts (n+i)) T (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) hT c₀ w₀,rfl,rfl,fun _ => rfl,hT,hstep⟩

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
