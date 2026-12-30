import ConformalPhi4.WardUnitLaws

/-! With no source, the single reading follows the moving insertion
exactly. This gives the scalar recurrence with no new volume assumption. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 3600000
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
variable {a a₀ : ℝ} (Q : Change F k j (sourceBound U.src T)) (E : Operators A g m C B k y)
    (M : MergeMap A g m k j Δ₀ y a) (Z : MergeMap A g m k 0 Δ₀ y a₀)
variable (laws : F.UnitLaws)

lemma nextSource_zero (L : ℕ) (Δ : ℝ) : nextSource L Δ 0 = 0 := by ext; simp [nextSource]

include laws hy in
lemma free_single (l : ℕ) (v : RealAt A y) :
    F.singleValue k (l+1) 0 v = F.singleValue (k+1) l 0 (other F.critical E rfl v) := by
  have h₁ := laws.swap k l 0 (located_zero _) y hy E v
  refine Eq.trans ?_ h₁
  simp only [singleValue,pairValue,pairRead,finalValue,propagate_zero,
    nextSource_zero,Complex.add_re,other_formula,F.free_formula,add_assoc,
    show k+(l+1)=k+1+l by omega]

include F laws hy ops hε hl in
theorem no_source (n l : ℕ) (v : RealAt A y) {t : ℝ} (hv : Spare v.val t)
    (hC : 0 < C) (hstep : D.MarkedBound P 10 ε C) :
    F.singleValue n l 0 v = finalValue A g m n l 0 v.val.val := by
  induction l generalizing n y t with
  | zero => exact F.end_single hε hl hy n 0 v hv
  | succ l ih =>
    obtain ⟨E,_⟩ := ops.maps n y
    have hs : Spare (other F.critical E rfl v).val (2*C*Anchored.size v.val) :=
      (Spare.free F.critical F.small hC hstep E v.val).move rfl
    rw [F.free_single hy E laws,ih rfl _ _ hs,finalValue,other_formula,finalValue,propagate_zero,
      show n+(l+1)=n+1+l by omega]

include F I h hu hs ops hε hl laws hy in
theorem unsubtracted (l : ℕ) (v : RealAt A y) (v' : RealAt A (parentMark P.L y)) (α : ℝ)
    {t : ℝ} (hv' : Spare v'.val t)
    (he : (E.free v.val).val = v'.val.val + α • unitMark A g m (k+1) {parentMark P.L y})
    (hsp : D.BulkSpare P 10 ε) :
    F.singleValue k (l+1) 0 v = α + F.singleValue (k+1) l 0 v' := by
  have hz : mass 0 ≤ 0 := by simp [mass]
  have hh := UnitLaws.split F I hu hs le_rfl ops hε hl E laws (located_zero _) hz
    hsp l (w' := (0:A.RealV)) hv' he
  have hunit : result A g m (k+1) l 0 (F.unitR (k+1)) = 1 := by
    rw [result,F.unit_data]
    exact h (k+1) l
  refine (F.free_single hy E laws l v).trans (hh.1.trans ?_)
  rw [hunit,mul_one,add_comm]

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
