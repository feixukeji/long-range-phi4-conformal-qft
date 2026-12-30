import ConformalPhi4.Point.Continue

/-! 同一中心块中的小移动从一开始就以单个场差插入。
首层利用单块支集，费用保留 Lipschitz 因子。 -/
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
variable {p q : ι → Stage A} {ν : Limit.Law} (d : Limit.PointCase F U ν)

open Dynamics.Frame EndPoint Initial FSp Limit.PointCase
variable {R K u : ℝ} {k j : ℕ} {x z : E3} {w : Blk} {sites : Set Blk}
local notation "Δ" => scalingDimension ε
local notation "β" => (P.L:ℝ)^(-scalingDimension ε)
local notation "M" => scalePrice P C ε K

lemma near_cube (h : ‖euclid x‖ ≤ 1/2) : x ∈ cube Δ₀.pos := by
  rw [mem_cube]
  intro z
  change |x z - ((0:ℤ):ℝ)| ≤ 1/2
  rw [Int.cast_zero,sub_zero]
  exact (PiLp.norm_apply_le (euclid x) z).trans h

omit [NeZero P.L] in
lemma diff_spare {p : MovingPath F Δ₀ 0} {q : MovingPath F Δ₀ x} :
    let v := difference p q (Limit.anchor_origin P 0) 0
    Spare v.val (2*Anchored.size v.val) := by
  intro v
  refine spare_single rfl fun Y hn => ?_
  change (difference p q (Limit.anchor_origin P 0) 0).val.val Y = _
  rw [difference_data,p.initial,q.initial,MovingState.start_val,MovingState.start_val,
    (p.site 0).value,(q.site 0).value,Pi.sub_apply,wickData,wickData,Limit.anchor_origin,
    Wick.off hn,Wick.off hn]
  funext φ
  simp

namespace Paths
variable (V : Paths F K) (r : ℕ) (hR : 0 < R)
  (hu : 0 < ‖euclid x‖) (hx : x ∈ cube Δ₀.pos)

omit [NeZero P.L] in
lemma close_cost (h₁ : ‖euclid x‖ ≤ 1) :
    let v := difference (V.run Δ₀ 0 rfl Projection.origin_cube) (V.run Δ₀ x rfl hx)
      (Limit.anchor_origin P 0)
    Fast F (V.moving r hR hu) 0 v ∧
      2*Anchored.size (v 0).val ≤ (V.moving r hR hu).expense 0 := by
  intro v
  have hi (j : ℕ) := V.close 0 x Projection.origin_cube hx j
  simp only [map_zero,zero_sub,norm_neg] at hi
  constructor
  · apply difference_fast
    intro i
    rw [zero_add]
    exact V.small_jump r hR hu h₁ (apply_nonneg _ _) (hi i)
  have hs : Anchored.size (v 0).val ≤ K * ‖euclid x‖ := by
    have h := hi 0
    rw [pow_zero,mul_one] at h
    exact h
  rw [V.move_fund,pow_zero,mul_one]
  refine (mul_le_mul_of_nonneg_left hs zero_le_two).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul V.lower ((Real.self_le_rpow_of_le_one hu.le h₁ gain_le).trans
    (le_mul_of_one_le_left (by positivity) (jump_one P))) hu.le V.price_pos.le

include d V hR hu hx in
theorem close_fit (h₁ : ‖euclid x‖ ≤ 1)
    (h₀ : Away P R 0 0 sites) (l : ℕ) (r : ℕ) :
    ∃ p : Stage A, Stage.Fit g m r 0 l 1 sites p ∧ p.diff = false ∧
      (∀ b, (p.raw b).seq = blendSeq (oneSeed A g m Δ₀ 0) (oneSeed A g m Δ₀ x) (-1)) ∧
      (∀ b, p.site b = Δ₀) ∧
      p.price = (absorbCap r * M * jumpFactor P) * (R^(-Δ) * (‖euclid x‖/R)^gainPower) := by
  let J := V.moving r hR hu
  let u := V.run Δ₀ 0 rfl Projection.origin_cube
  let w := V.run Δ₀ x rfl hx
  let v := difference u w (Limit.anchor_origin P 0)
  have hv : BeforeShift A {Δ₀} (blendSeq (oneSeed A g m Δ₀ 0) (oneSeed A g m Δ₀ x) (-1))
      (v 0).val.val := by
    unfold v
    rw [difference_data,u.initial,w.initial,MovingState.start_val,MovingState.start_val]
    have hu' := seed_before d (u.site 0).lev (u.site 0).mark
    have hw' := seed_before d (w.site 0).lev (w.site 0).mark
    rw [(u.site 0).value] at hu'
    rw [(w.site 0).value] at hw'
    rw [(u.site 0).value,(w.site 0).value]
    exact hu'.minus hw'
  let z : Packet A := ⟨_,rfl,(v 0).val,_,hv⟩
  obtain ⟨hF,hc⟩ := V.close_cost r hR hu hx h₁
  have hz : Spare z.value (J.expense 0) := (diff_spare (p := u) (q := w)).mono hc
  have hr : z.IsReal := (v 0).property
  let p : J.Layer A g m 0 := Leaf.start 0 hr hz (hF.sign 0 le_rfl)
  have hp' : p.tracks Δ₀ (v 0).val := ⟨rfl,rfl⟩
  exact ⟨J.simple p,hF.fit d le_rfl hp' h₀ l,rfl,fun _ => rfl,fun _ => rfl,V.move_amount r hR hu⟩

end Paths
end
end ConformalPhi4.Point
