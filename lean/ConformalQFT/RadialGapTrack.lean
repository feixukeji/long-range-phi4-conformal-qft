import ConformalQFT.Continuum
import ConformalPhi4.Point.Estimates

/-! Iteration on a central mark. After removing a scalar at each step
the norm contracts with the reference rate. The additional weight needed
for contact estimates is restored by the next step. -/

namespace ConformalQFT.Radial.Mark
open MeasureTheory Set Filter Topology ConformalPhi4
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Dynamics Dynamics.Frame FSp
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε g m C B : ℝ} {A : D.Dynamics P ε} {U : PairPlan P}
    {F : Dynamics.Frame A g m C B} {ν : Law} {n : ℕ} {odd : Bool} {a : ℝ}
local notation "r" => Abstract.rate P.L (scalingDimension ε)

def stripped (F : Dynamics.Frame A g m C B) (n : ℕ) (v : A.RealV) : ℕ → A.RealV
  | 0 => v
  | i+1 => F.restR (n+i) (stripped F n v i)

def evolved (F : Dynamics.Frame A g m C B) (n : ℕ) (v : A.RealV) : ℕ → A.RealV
  | 0 => v
  | i+1 => F.freeR (n+i) (evolved F n v i)

theorem evolved_val (F : Dynamics.Frame A g m C B) (n : ℕ) (v : A.RealV) (k : ℕ) :
    (evolved F n v k).val.val = Initial.propagate A g m n 0 v.val.val k := by
  induction k with
  | zero => rfl
  | succ i ih =>
    rw [evolved, F.free_formula, ih, Initial.propagate, source_empty, Projection.rename_apply]

theorem stripped_bound (G : F.Context U) (n : ℕ) (v : A.RealV) (k : ℕ) :
    Anchored.size (stripped F n v k).val ≤ r^k * Anchored.size v.val := by
  have hp : 0 < r := Real.rpow_pos_of_pos (zero_lt_one.trans P.L1) _
  induction k with
  | zero => simp [stripped]
  | succ i ih =>
    rw [stripped, pow_succ', mul_assoc]
    exact (F.scalar_bounds G.scalar _ _).2.2.1.trans (mul_le_mul_of_nonneg_left ih hp.le)

lemma parity_iff (v : A.RealV) (odd : Bool) :
    Parity A (PairPlan.sign odd) v.val.val ↔ A.realEven v = if odd then 0 else v := by
  constructor
  · intro h
    apply Subtype.ext
    rw [realEven_apply, pure_even h]
    split <;> rfl
  intro h
  cases odd
  · simp only [Bool.false_eq_true, if_false] at h
    have hv := NoiseMap.parity_even v.val
    rw [← realEven_apply, h] at hv
    exact hv
  · simp only [if_true] at h
    have hv := NoiseMap.parity_odd v.val
    rw [← realEven_apply, h, Submodule.coe_zero, sub_zero] at hv
    exact hv

lemma stripped_parity {v : A.RealV} (hv : Parity A (PairPlan.sign odd) v.val.val)
    (n k : ℕ) : Parity A (PairPlan.sign odd) (stripped F n v k).val.val := by
  induction k with
  | zero => exact hv
  | succ i ih =>
    rw [parity_iff, stripped, ← F.restR_even, (parity_iff _ _).mp ih]
    split <;> simp

def track (F : Dynamics.Frame A g m C B) (n : ℕ) (v : A.RealV)
    (hv : Parity A (PairPlan.sign odd) v.val.val) : Track F n odd where
  v := stripped F n v
  α i := F.scalarR (n+i) (stripped F n v i)
  parity := stripped_parity hv n
  zero i ho := by
    rw [← F.scalarR_even, (parity_iff _ _).mp (stripped_parity hv n i), if_pos ho, map_zero]
  step i := by rw [stripped, F.identityR, add_comm (F.scalarR _ _ • _)]

def trackPrice (P : Plan N) (C : ℝ) := 1 + scalarPrice P + (2*C + scalarPrice P * Spare.unitPrice P)

lemma trackPrice_pos (P : Plan N) (hc : 0 < C) : 0 < trackPrice P C := by
  have := scalarPrice_pos P
  have := Spare.unit_pos P
  unfold trackPrice
  positivity

theorem track_fits (G : F.Context U) (n : ℕ) (v : A.RealV)
    (hv : Parity A (PairPlan.sign odd) v.val.val) (ha : Spare v.val a) :
    (track F n v hv).Fits (fun _ => trackPrice P C * a) := by
  let q := track F n v hv
  have hq (i : ℕ) : Anchored.size (q.v i).val ≤ a := by
    have hp : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg _) _
    exact (stripped_bound G n v i).trans
      ((mul_le_of_le_one_left (apply_nonneg _ _) (pow_le_one₀ hp (rate_lt A).le)).trans ha.size_le)
  have hc := G.cp
  have hs := scalarPrice_pos P
  have hu := Spare.unit_pos P
  have hd (i : ℕ) : |q.α i| ≤ scalarPrice P * a :=
    (F.scalar_bounds G.scalar (n+i) (q.v i)).2.1.trans (mul_le_mul_of_nonneg_left (hq i) hs.le)
  have h₁ : 1 ≤ trackPrice P C := by unfold trackPrice; linarith [mul_pos hs hu]
  have h₂ : scalarPrice P ≤ trackPrice P C := by unfold trackPrice; linarith [mul_pos hs hu]
  intro i
  refine ⟨?_, (hd i).trans (mul_le_mul_of_nonneg_right h₂ ha.1)⟩
  cases i with
  | zero => exact ha.mono (le_mul_of_one_le_left ha.1 h₁)
  | succ i =>
    refine (q.after G i).mono ((add_le_add (mul_le_mul_of_nonneg_left (hq i) (by positivity))
      (mul_le_mul_of_nonneg_right (hd i) hu.le)).trans ?_)
    have h₃ : 2*C + scalarPrice P * Spare.unitPrice P ≤ trackPrice P C :=
      le_add_of_nonneg_left (by positivity)
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h₃ ha.1)

end
end ConformalQFT.Radial.Mark
