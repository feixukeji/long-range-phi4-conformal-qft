import ConformalPhi4.Point.Paths

/-! 固定阶、尺度和振幅常数。移动点的价格恰多出
(移动距离 / 最近距离)^(1−2η)。 -/
open Finset MeasureTheory Filter Topology
namespace ConformalPhi4.Point
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Dynamics Volume Labels
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L]
  {ι : Type} [DecidableEq ι] {s : Finset ι} {i j : ι} {y : Blk} {B : Finset Blk}
  {n l r : ℕ} {a b t C H : ℝ} {U : PairPlan P}
  {F : Dynamics.Frame A g m C H}

open Dynamics.Frame Initial FSp Limit.PointCase
variable {R K u : ℝ} {k j : ℕ} {x : E3}
local notation "Δ" => scalingDimension ε
local notation "β" => (P.L:ℝ)^(-scalingDimension ε)
local notation "M" => scalePrice P C ε K
omit [NeZero P.L]

lemma Affordable.mono {c f : ℝ} (h : Affordable P C ε a c f) (hle : a ≤ b) :
    Affordable P C ε b c f :=
  ⟨h.old.trans hle,h.raw.trans hle,h.cut.trans hle,h.now.trans hle⟩

lemma cross_rate (P : Plan N) (ε : ℝ) (k : ℕ) :
    ((P.L:ℝ)^(-scalingDimension ε))^k =
      ((P.L:ℝ)^k)^gainPower * pointRem P ε ^ k := by
  have hp := zero_lt_one.trans P.L1
  rw [pointRem_eq,← Real.rpow_natCast_mul hp.le,← Real.rpow_mul_natCast hp.le,
    ← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
  congr 1
  ring

lemma cross_budget (P : Plan N) (ε : ℝ) (hu : 0 < u) (hk : (P.L:ℝ)^k ≤ 4*P.L*u) :
    ((P.L:ℝ)^(-scalingDimension ε))^k ≤ jumpFactor P * u^gainPower * pointRem P ε ^ k := by
  rw [cross_rate]
  exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow (by positivity) hk gain_pos.le).trans_eq
    (Real.mul_rpow (by positivity) hu.le)) (pow_nonneg (rem_pos P ε).le _)

namespace Paths
variable (V : Paths F K) (r : ℕ) (hR : 0 < R)
include V hR

def regular (V : Paths F K) (r : ℕ) (hR : 0 < R) : Schedule P :=
  ⟨r,Δ,by linarith [Initial.dim_lower A],by linarith [Initial.dim_upper A],M,R,V.price_pos,hR⟩

def moving (V : Paths F K) (r : ℕ) (hR : 0 < R) (hu : 0 < u) : Schedule P :=
  ⟨r,Δ+gainPower,by linarith [Initial.dim_lower A,gain_pos],
    by linarith [Initial.dim_upper A,gain_le],M*(jumpFactor P*u^gainPower),R,
    mul_pos V.price_pos (mul_pos (zero_lt_one.trans_le (jump_one P))
      (Real.rpow_pos_of_pos hu _)),hR⟩

lemma move_fund (hu : 0 < u) (k : ℕ) :
    (V.moving r hR hu).expense k = M * (jumpFactor P*u^gainPower) * pointRem P ε ^ k := by
  rw [pointRem_eq]; rfl

lemma pre (hu : 0 < u) (hk : (P.L:ℝ)^k ≤ 4*P.L*u) :
    (V.regular r hR).expense k ≤ (V.moving r hR hu).expense k := by
  rw [V.move_fund]
  exact (mul_le_mul_of_nonneg_left (cross_budget P ε hu hk) V.price_pos.le).trans_eq
    (mul_assoc ..).symm

lemma after (hu : 0 < u) {a : ℝ} (ha : 0 ≤ a)
    (hb : a ≤ K * (jumpFactor P*u^gainPower) * pointRem P ε ^ j) :
    a ≤ (V.moving r hR hu).expense (j+1) ∧
      2*C*a ≤ (V.moving r hR hu).expense (j+1) := by
  have hf := V.factor_one
  have hp := rem_pos P ε
  have he : stepFactor P C ε * a ≤ (V.moving r hR hu).expense (j+1) := by
    rw [V.move_fund,scalePrice,pow_succ]
    have hx : 0 ≤ stepFactor P C ε * (K * (jumpFactor P*u^gainPower) * pointRem P ε ^ j) :=
      mul_nonneg (zero_le_one.trans hf) (ha.trans hb)
    refine (mul_le_mul_of_nonneg_left hb (zero_le_one.trans hf)).trans
      ((le_mul_of_one_le_left hx one_le_two).trans_eq ?_)
    field_simp
  have h₂ : 2*C ≤ stepFactor P C ε := by unfold stepFactor; linarith [feeFactor_pos A]
  exact ⟨(le_mul_of_one_le_left ha hf).trans he,(mul_le_mul_of_nonneg_right h₂ ha).trans he⟩

lemma late (hu : 0 < u) (hk : (P.L:ℝ)^k ≤ 4*P.L*u)
    (ha : 0 ≤ a) (hb : a ≤ K * β^k * pointRem P ε ^ j) :
    a ≤ (V.moving r hR hu).expense (k+j+1) ∧
      2*C*a ≤ (V.moving r hR hu).expense (k+j+1) := by
  have hp := rem_pos P ε
  refine V.after r hR hu ha (hb.trans ?_)
  rw [pow_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
    (cross_budget P ε hu hk) V.pos.le).trans_eq (mul_assoc ..).symm) (by positivity)

lemma small_jump (hu : 0 < u) (h₁ : u ≤ 1) (ha : 0 ≤ a) (hb : a ≤ K*u*pointRem P ε ^ j) :
    a ≤ (V.moving r hR hu).expense (j+1) ∧
      2*C*a ≤ (V.moving r hR hu).expense (j+1) := by
  have hp := rem_pos P ε
  have hl : u ≤ u^gainPower := Real.self_le_rpow_of_le_one hu.le h₁ gain_le
  exact V.after r hR hu ha (hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hl.trans (le_mul_of_one_le_left
      (by positivity) (jump_one P))) V.pos.le) (by positivity)))

lemma move_amount (hu : 0 < u) :
    (V.moving r hR hu).amount = (absorbCap r * M * jumpFactor P) *
      (R^(-Δ) * (u/R)^gainPower) := by
  change absorbCap r * (M * (jumpFactor P * u ^ gainPower)) * R^(-(Δ + gainPower)) = _
  rw [Real.div_rpow hu.le hR.le,neg_add,Real.rpow_add hR,Real.rpow_neg hR.le gainPower]
  ring

end Paths
end
end ConformalPhi4.Point
