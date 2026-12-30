import ConformalPhi4.WardSpareSource
import ConformalPhi4.WardSpareFill

/-! The source residual after projecting a scalar. Both estimates
are at weight one, so collection at a second anchor is allowed. -/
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
variable (hC : 0 < C) (hstep : D.MarkedBound P 10 ε C)
  (hj : Ward1.BC j) (ht : mass j ≤ T)
  (Q : Change F k j (sourceBound U.src T))

include hC hstep in
lemma free_spare (k : ℕ) (v : A.RealV) :
    Spare (F.freeR k v).val (2*C * Anchored.size v.val) :=
  (Spare.free F.critical F.small hC hstep (F.step k) v.val).move (parent_origin P)

lemma unit_spare (hm : D.BulkSpare P 10 ε) (k : ℕ) :
    Spare (F.unitR k).val (Spare.unitPrice P) :=
  Spare.unit F.critical hm F.small.1.1 rfl (F.unit_data k)

def residualStep (c d : ℝ) (z z' u : A.RealV) :=
  F.freeR k u - d • z' + Q.map (c • z + u)

private lemma same_diag {X : Type} [AddCommGroup X] [Module ℝ X]
    (E q : Module.End ℝ X) (v : X) (he : E v = v) :
    E (q (E v)) + (q (v - E v) - E (q (v - E v))) = E (q v) := by simp [he]

private lemma distribute {X : Type} [AddCommGroup X] [Module ℝ X]
    (E q L : Module.End ℝ X) (v u w : X) (d : ℝ) (hf : L (E u) = E (L u)) :
    E (L u - d • w + q (v+u)) = L (E u) - d • E w + (E (q u) + E (q v)) := by
  rw [map_add E,map_sub,map_smul,hf,map_add q,map_add E,add_comm (E (q v))]

include hu hC hstep hj ht in
theorem residual_spare (c d : ℝ) {z z' : A.RealV} (u : A.RealV)
    (hz : A.realEven z = z) (hz' : Anchored.size z.val ≤ unitCap P)
    (ht' : Spare z'.val a) :
    let V := F.residualStep Q c d z z' u
    let b := Anchored.size u.val
    let e := Anchored.size (A.realEven u).val
    let J := sourceBound U.src T
    Spare V.val (2*C*b + |d| *a + J*mass j*(|c| *unitCap P+b)) ∧
    Spare (A.realEven V).val (2*C*e + |d| *a +
      (J*mass j*b + J*mass j^2*(|c| *unitCap P))) := by
  intro V b e J
  have hJ : 0 < J := sourceBound_pos _ _
  have hm : 0 ≤ mass j := integral_nonneg fun _ => abs_nonneg _
  let t := c • z
  have he : A.realEven t = t := by unfold t; rw [map_smul,hz]
  have hh : Anchored.size t.val ≤ |c| * unitCap P := by
    unfold t; rw [Submodule.coe_smul_of_tower,map_smul_eq_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hz' (abs_nonneg _)
  have hq : Spare (Q.map (t+u)).val (J * mass j * (|c| * unitCap P+b)) :=
    (Q.spare hu.source hj ht _).1.mono (mul_le_mul_of_nonneg_left
      ((map_add_le_add Anchored.size t.val u.val).trans (add_le_add hh le_rfl)) (by positivity))
  have hf := (F.free_spare hC hstep k u).sub (ht'.smul d)
  refine ⟨hf.add hq,?_⟩
  have hd : diagonalR A Q.map t = A.realEven (Q.map t) := by
    exact same_diag (X := A.RealV) A.realEven Q.map t he
  have hd' := (Q.spare hu.source hj ht t).2
  rw [hd] at hd'
  have h₁ := hd'.mono (mul_le_mul_of_nonneg_left hh (show 0 ≤ J*mass j^2 by positivity))
  have h₂ := (Q.spare hu.source hj ht u).1.even
  have h₃ := (F.free_spare hC hstep k (A.realEven u)).sub (ht'.even.smul d)
  have hv : A.realEven V = F.freeR k (A.realEven u) - d • A.realEven z' +
      (A.realEven (Q.map u) + A.realEven (Q.map t)) := by
    exact distribute (X := A.RealV) A.realEven Q.map (F.freeR k) t u z' d (F.free_parity k u)
  rw [hv]
  exact h₃.add (h₂.add h₁)

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
