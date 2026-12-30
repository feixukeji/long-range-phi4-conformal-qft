import ConformalPhi4.Point.Follow

/-! 两种单点价格的公共常数，同时覆盖振幅、校正系数、
相遇后差分以及起始同块差分。 -/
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

open Initial Dynamics.Frame FSp Limit.PointCase
variable {R K u : ℝ} {k : ℕ} {x z : E3} {w : Blk}
local notation "Δ" => scalingDimension ε
local notation "β" => (P.L:ℝ)^(-scalingDimension ε)

def gainPower : ℝ := 1 - 2 * Abstract.η
lemma gain_pos : 0 < gainPower := by norm_num [gainPower,Abstract.η]
lemma gain_le : gainPower ≤ 1 := by norm_num [gainPower,Abstract.η]

def scalePrice (P : Plan N) (C ε K : ℝ) :=
  2 * stepFactor P C ε * K / pointRem P ε

def jumpFactor (P : Plan N) := (4 * (P.L:ℝ))^gainPower

lemma jump_one (P : Plan N) : 1 ≤ jumpFactor P :=
  Real.one_le_rpow (one_le_mul_of_one_le_of_one_le (by norm_num) P.L1.le) gain_pos.le

lemma rem_pos (P : Plan N) (ε : ℝ) : 0 < pointRem P ε :=
  Real.rpow_pos_of_pos (zero_lt_one.trans P.L1) _

omit [NeZero P.L] in
lemma basic_rates (A : D.Dynamics P ε) : 0 < β ∧ β ≤ 1 ∧ pointRem P ε ≤ β := by
  have hΔ := Initial.dim_lower A
  exact ⟨Real.rpow_pos_of_pos (zero_lt_one.trans P.L1) _,
    Real.rpow_le_one_of_one_le_of_nonpos P.L1.le (by linarith),
    Real.rpow_le_rpow_of_exponent_le P.L1.le (by norm_num [Abstract.η]; linarith)⟩

lemma pointRem_eq (P : Plan N) (ε : ℝ) :
    pointRem P ε = (P.L:ℝ)^(-(scalingDimension ε + gainPower)) := by
  unfold pointRem gainPower
  congr 1
  ring

structure Paths (F : Dynamics.Frame A g m C H) (K : ℝ) where
  cp : 0 < C
  pos : 0 < K
  wick : wickPrice P ε .linear ≤ K
  run : ∀ (y : Blk) (x : E3), y.lev = 0 → x ∈ cube y.pos → MovingPath F y x
  bounds : ∀ y x hy hx k, Anchored.size ((run y x hy hx).v k).value ≤ K*β^k ∧
    stepSum ((run y x hy hx).v k) ≤ K*β^(k+1)
  fast : ∀ y w x z hy hw hx hz k (e : anchorAt P.L y k = Δ₀) (f : anchorAt P.L w k = Δ₀) j,
    amplitudeSize (run y x hy hx) (run w z hw hz) e f j ≤ K * β^k * pointRem P ε ^ j
  close : ∀ x z hx hz j, amplitudeSize (run Δ₀ x rfl hx) (run Δ₀ z rfl hz)
    (Limit.anchor_origin P 0) (Limit.anchor_origin P 0) j ≤ K * ‖euclid x-euclid z‖ * pointRem P ε ^ j

omit [NeZero P.L] in
include d in
theorem paths_exist (h : Limit.TrialRoom D P ε) : ∃ K, Nonempty (Paths F K) := by
  obtain ⟨a,ha,v,hv,hf,hc⟩ := d.amplitude_estimates h
  let k := max (wickPrice P ε .linear) (max a (max (fastPrice A a) (diffPrice A)))
  have hw : wickPrice P ε .linear ≤ k := le_max_left ..
  have hh : a ≤ k := le_trans (le_max_left ..) (le_max_right ..)
  have h₁ : fastPrice A a ≤ k := le_trans (le_max_left ..)
    (le_trans (le_max_right ..) (le_max_right ..))
  have h₂ : diffPrice A ≤ k := le_trans (le_max_right ..)
    (le_trans (le_max_right ..) (le_max_right ..))
  have := (basic_rates A).1
  have := rem_pos P ε
  refine ⟨k,⟨⟨d.ctx.cp,(wickPrice_pos A _).trans_le hw,hw,v,?_,?_,?_⟩⟩⟩
  · intro y x hy hx j
    exact ⟨(hv _ _ hy hx j).1.trans (mul_le_mul_of_nonneg_right hh (by positivity)),
      (hv _ _ hy hx j).2.trans (mul_le_mul_of_nonneg_right hh (by positivity))⟩
  · intro y w x z hy hw hx hz i e f j
    exact (hf y w x z hy hw hx hz i e f j).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (by positivity)) (by positivity))
  intro x z hx hz j
  exact (hc x z hx hz j).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)) (by positivity))

namespace Paths
variable (V : Paths F K)
omit [NeZero P.L]
include V

lemma factor_one : 1 ≤ stepFactor P C ε := by
  unfold stepFactor
  linarith [V.cp,feeFactor_pos A]

lemma lower : 2*K ≤ scalePrice P C ε K := by
  obtain ⟨_,h,h'⟩ := basic_rates A
  rw [scalePrice,le_div_iff₀ (rem_pos P ε)]
  have := V.pos
  exact (mul_le_of_le_one_right (by positivity) (h'.trans h)).trans
    (by simpa using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left V.factor_one zero_le_two) V.pos.le)

lemma price_pos : 0 < scalePrice P C ε K := (mul_pos zero_lt_two V.pos).trans_le V.lower

lemma payment (k : ℕ) :
    stepFactor P C ε * (K * β^k) ≤ fund P Δ (scalePrice P C ε K) (k+1) := by
  have hk := V.pos
  have h₀ := rem_pos P ε
  have hf := zero_lt_one.trans_le V.factor_one
  have ⟨hβ,_,hl⟩ := basic_rates A
  rw [fund,scalePrice,pow_succ,div_mul_eq_mul_div,le_div_iff₀ h₀]
  refine (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ stepFactor P C ε * (K * β^k))).trans ?_
  nlinarith only [show 0 ≤ stepFactor P C ε * K * β^k * β by positivity]

lemma enough (y : Blk) (x : E3) (hy : y.lev = 0) (hx : x ∈ cube y.pos) (k : ℕ) :
    let v := (V.run y x hy hx).v k
    Affordable P C ε (fund P Δ (scalePrice P C ε K) (k+1)) (Anchored.size v.value) (stepSum v) := by
  have hK := V.pos
  have ⟨hb,hb',_⟩ := basic_rates A
  exact affordable A V.cp (by positivity) (V.bounds _ _ hy hx k).1
    ((V.bounds _ _ hy hx k).2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hb.le hb' (Nat.le_succ k)) hK.le)) (V.payment k)

end Paths
end
end ConformalPhi4.Point
