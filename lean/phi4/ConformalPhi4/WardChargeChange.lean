import ConformalPhi4.WardMergeCharges

/-! The charge of subtracting a scalar multiple, and of changing
the source on an insertion with a fixed field parity. -/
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
open PairPlan (component)
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)
variable {odd : Bool} {w d a b e : ℝ}
open PairPlan (sign component_size)
variable {s : ℝ} {v : A.RealV}

lemma pure_even {v : A.V y} (hv : Parity A (sign odd) v.val) :
    Anchored.even v = if odd then 0 else v := by
  apply Subtype.ext
  funext X φ
  rw [NoiseMap.even_value,hv]
  cases odd <;> simp [sign] <;> ring

lemma pure_cross {v : A.V y} (hv : Parity A (sign odd) v.val) :
    component (!odd) v = 0 := by
  rw [component,pure_even hv]
  cases odd <;> simp

private lemma diagonal_on {X : Type} [AddCommGroup X] [Module ℝ X]
    (E q : Module.End ℝ X) (v : X) (he : E v = if odd then 0 else v) :
    E (q (E v)) + (q (v - E v) - E (q (v - E v))) = if odd then q v - E (q v) else E (q v) := by
  cases odd <;> simp [he]

lemma pure_diagonal (q : Module.End ℝ A.RealV) (hv : Parity A (sign odd) v.val.val) :
    component odd (q v).val = (diagonalR A q v).val := by
  have h : A.realEven v = if odd then 0 else v := by
    apply Subtype.ext
    rw [realEven_apply,pure_even hv]
    split <;> rfl
  have ht : diagonalR A q v = if odd then q v - A.realEven (q v) else A.realEven (q v) :=
    diagonal_on (X := A.RealV) A.realEven q v h
  rw [ht]; cases odd <;> rfl

lemma Charges.scalar (hw : 0 ≤ w) (hs' : 0 ≤ s) (he : 0 ≤ e) (hb : 0 ≤ b)
    (hp : Parity A (sign odd) v.val.val) (hv : Anchored.size v.val ≤ w) :
    Charges odd s w d a b e (d • v) := by
  constructor
  · simp only [Submodule.coe_smul_of_tower,PairPlan.component_smul,map_smul_eq_mul,Real.norm_eq_abs]
    have h₁ := mul_le_mul_of_nonneg_left ((component_size odd _).trans hv) (abs_nonneg d)
    rw [mul_comm |d| w] at h₁
    exact h₁.trans (by linarith only [show 0 ≤ w*e by positivity,show 0 ≤ w*(s*b) by positivity,
      show 0 ≤ w*(s^2*|a|) by positivity])
  · simp only [Submodule.coe_smul_of_tower,PairPlan.component_smul,pure_cross hp,smul_zero,map_zero]
    positivity

def changePrice (U : PairPlan P) (T : ℝ) :=
  max (sourceBound U.src T * T) (sourceBound U.src T * T^2)

lemma changePrice_nn (U : PairPlan P) (T : ℝ) : 0 ≤ changePrice U T :=
  (mul_nonneg (sourceBound_pos U.src T).le (sq_nonneg _)).trans (le_max_right _ _)

lemma Change.charges (Q : Change F n j (sourceBound U.src T)) (hs' : 0 ≤ s)
    (ht : mass j ≤ T*s) (he : 0 ≤ e) (hb : 0 ≤ b)
    (hp : Parity A (sign odd) v.val.val) (hv : Anchored.size v.val ≤ w) :
    Charges odd s (changePrice U T * w) d a b e (a • Q.map v) := by
  have hw := (apply_nonneg _ _).trans hv
  have hc := changePrice_nn U T
  have hj : 0 ≤ mass j := integral_nonneg fun _ => abs_nonneg _
  have hq := sourceBound_pos U.src T
  have hh : sourceBound U.src T * mass j ≤ changePrice U T * s := by
    calc
      _ ≤ sourceBound U.src T * (T*s) := by gcongr
      _ = sourceBound U.src T * T * s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hs'
  have hh' : sourceBound U.src T * mass j^2 ≤ changePrice U T * s^2 := by
    calc
      _ ≤ sourceBound U.src T * (T*s)^2 := by gcongr
      _ = sourceBound U.src T * T^2 * s^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  constructor
  · simp only [Submodule.coe_smul_of_tower,PairPlan.component_smul,map_smul_eq_mul,Real.norm_eq_abs,
      pure_diagonal Q.map hp]
    apply le_add_of_nonneg_of_le (by positivity)
    exact (mul_le_mul_of_nonneg_left ((Q.field_diag v).trans (mul_le_mul hh' hv
      (apply_nonneg _ _) (by positivity))) (abs_nonneg a)).trans_eq (by ring)
  · simp only [Submodule.coe_smul_of_tower,PairPlan.component_smul,map_smul_eq_mul,Real.norm_eq_abs]
    apply le_add_of_nonneg_of_le (by positivity)
    exact (mul_le_mul_of_nonneg_left ((component_size (!odd) _).trans ((Q.field v).trans
      (mul_le_mul hh hv (apply_nonneg _ _) (by positivity)))) (abs_nonneg a)).trans_eq (by ring)

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
