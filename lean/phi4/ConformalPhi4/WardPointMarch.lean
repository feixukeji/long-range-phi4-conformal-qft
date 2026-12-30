import ConformalPhi4.WardContactBudget

/-! Following an actual real mark without scalar subtraction. This
also supplies a finite prefix for a projected path. -/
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

open Initial Volume BoxStep
open scoped SchwartzMap
variable {U : PairPlan P} {K T J R M : ℝ} {r l : ℕ} {f : Test} {x : R3}
  {odd : Bool} {b : ℕ → ℝ}
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)
variable {F} (G : Context F U) {a : ℝ} (hy : y.lev = 0)
  {u : RealAt A y} (hp : Parity A (PairPlan.sign odd) u.val.val) (hs : Spare u.val a)

def rawRate (C : ℝ) := max 1 (2*C)

lemma rawRate_pos (C : ℝ) : 0 < rawRate C := zero_lt_one.trans_le (le_max_left _ _)

lemma source_empty (L : ℕ) (d : ℝ) (i : ℕ) : sourceAt L d 0 i = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [sourceAt_succ,ih,nextSource_zero]

include G hy hp hs in
theorem Context.unmarked (n : ℕ) :
    ∃ V : PointPath A g m C B n y odd 1 (fun i => a * rawRate C ^ i),
      V.v 0 = u ∧ (∀ i, V.α i = 0) ∧
      ∀ i, (V.v i).val.val = propagate A g m n 0 u.val.val i := by
  obtain ⟨_,_,ops⟩ := G.ops
  let E (i : ℕ) := (ops.maps (n+i) (anchorAt P.L y i)).choose
  let v : ∀ i, RealAt A (anchorAt P.L y i) := Nat.rec (motive := fun i =>
    RealAt A (anchorAt P.L y i)) u (fun i z => other F.critical (E i) rfl z)
  have hE (i : ℕ) : (v (i+1)).val = (E i).free (v i).val := rfl
  have hpar (i : ℕ) : Parity A (PairPlan.sign odd) (v i).val.val := by
    induction i with
    | zero => exact hp
    | succ i ih => exact pure_free F.critical (E i) (v i).val ih
  have hcost (i : ℕ) : Spare (v i).val (a * rawRate C ^ i) := by
    induction i with
    | zero => rw [pow_zero,mul_one]; exact hs
    | succ i ih =>
      have he := Spare.free F.critical F.small G.cp G.step (E i) (v i).val
      have hb := mul_le_mul (show 2*C ≤ rawRate C from le_max_right _ _) ih.size_le
        (apply_nonneg _ _) (rawRate_pos _).le
      exact he.mono (hb.trans_eq (by rw [pow_succ]; ring))
  have he (i : ℕ) : (v i).val.val = propagate A g m n 0 u.val.val i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [propagate,source_empty,← ih]
      exact (E i).free_formula F.critical _
  refine ⟨⟨hy,v,fun _ => 0,E,hpar,fun i => (hcost i).size_le,fun i => ?_,
    fun i => ?_,fun _ _ => rfl,fun i => ?_⟩,rfl,fun _ => rfl,he⟩
  · rw [one_mul]; exact hcost i
  · rw [abs_zero,one_mul]; exact (hcost i).1
  · rw [zero_smul,add_zero]; rfl

include G hy hp hs in
theorem Context.marched (n : ℕ) :
    let z := anchorAt P.L y n
    ∃ V : PointPath A g m C B n z odd 1 (fun i => a * rawRate C ^ (n+i)),
      (V.v 0).val.val = propagate A g m 0 0 u.val.val n ∧
      Spare (V.v 0).val (a * rawRate C ^ n) := by
  obtain ⟨p,_,_,he⟩ := G.unmarked hy hp hs 0
  have hsv := p.spare n
  rw [one_mul] at hsv
  obtain ⟨q,hq,_,_⟩ := G.unmarked (anchor_level P.L hy n) (p.parity n) hsv n
  have hb : (fun i => a * rawRate C ^ (n+i)) = fun i => a * rawRate C ^ n * rawRate C ^ i := by
    funext i; rw [pow_add,mul_assoc]
  dsimp only
  rw [hb]
  exact ⟨q,by rw [hq,he],by rw [hq]; exact hsv⟩

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
