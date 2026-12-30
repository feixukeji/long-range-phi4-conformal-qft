import ConformalPhi4.Point.Grid

/-! 已接触簇的价格与最近邻乘积的比较。 -/
open Finset MeasureTheory Filter Topology
namespace ConformalPhi4.Point
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Dynamics Volume Labels
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L]
  {ι : Type} [DecidableEq ι] {s : Finset ι} {i j : ι} {y : Blk} {B : Finset Blk}
  {l r : ℕ} {a b t C H : ℝ} {U : PairPlan P}
  {F : Dynamics.Frame A g m C H}
variable {n : ℕ} {x z : Fin n → R3} {e f : Finset (Fin n)} {i j : Fin n}
  {ν : Limit.Law} (d : Limit.PointCase F U ν)

open FSp EndPoint Polymer Extraction Dynamics.Frame
variable {hn : 2 ≤ n} {k : ℕ} {K : ℝ}
local notation "Δ" => scalingDimension ε

def weightAtPoints (hn : 2 ≤ n) (δ : ℝ) (x : Fin n → R3) (e : Finset (Fin n)) :=
  ∏ j ∈ e, neighborDistance hn x j ^ (-δ)

lemma points_pos (hn : 2 ≤ n) (δ : ℝ) (hx : x ∈ Conf (Fin n) R3) (e : Finset (Fin n)) :
    0 < weightAtPoints hn δ x e :=
  prod_pos fun j _ => Real.rpow_pos_of_pos (near_pos hn hx j) _

lemma diam_one (n : ℕ) : 1 ≤ diameterCap n := (by norm_num : (1:ℝ) ≤ 8).trans (diameter_big n)
lemma diam_pos (n : ℕ) : 0 < diameterCap n := zero_lt_one.trans_le (diam_one _)

lemma bare_lower {R a : ℝ} (hR : 0 < R) (h : R ≤ diameterCap n)
    (ha : 0 ≤ a) (ha' : a ≤ 1) : 1 ≤ diameterCap n * R^(-a) := by
  rw [Real.rpow_neg hR.le,← div_eq_mul_inv,one_le_div (Real.rpow_pos_of_pos hR a)]
  exact (Real.rpow_le_rpow hR.le h ha).trans (Real.rpow_le_self_of_one_le (diam_one _) ha')

omit [NeZero P.L] in
lemma cluster_weight (A : D.Dynamics P ε) (hn : 2 ≤ n) (hx : x ∈ Conf (Fin n) R3)
    (he : e ∈ groupsAt P x) (hl : 1 < e.card) :
    1 ≤ diameterCap n ^ n * weightAtPoints hn Δ x e := by
  have h (j) (hj : j ∈ e) := bare_lower (near_pos hn hx j) (cluster_near hn he hl hj)
    (show 0 ≤ Δ by linarith [Initial.dim_lower A]) (by linarith [Initial.dim_upper A])
  have ht := one_le_prod h
  rw [prod_mul_distrib,prod_const] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (diam_one n)
    (by simpa using card_le_univ e : e.card ≤ n)) (points_pos hn Δ hx e).le)

lemma gain_lower (hn : 2 ≤ n) (hx : x ∈ Conf (Fin n) R3) (hi : neighborDistance hn x i ≤ diameterCap n)
    (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1) :
    u ≤ diameterCap n * (u / neighborDistance hn x i)^gainPower := by
  have hv := bare_lower (near_pos hn hx i) hi gain_pos.le gain_le
  rw [Real.rpow_neg (near_pos hn hx i).le] at hv
  rw [Real.div_rpow hu.le (near_pos hn hx i).le,div_eq_mul_inv,mul_left_comm]
  exact (Real.self_le_rpow_of_le_one hu.le hu' gain_le).trans
    (le_mul_of_one_le_right (by positivity) hv)

def startCost (A : D.Dynamics P ε) (n : ℕ) := 1 + 3*clusterTotal A n
def clusterPrice (A : D.Dynamics P ε) (C : ℝ) (n : ℕ) :=
  carryPrice P C ε * startCost A n * diameterCap n ^ n * diameterCap n
def fieldPrice (P : Plan N) (C ε K : ℝ) (n : ℕ) :=
  absorbCap n * scalePrice P C ε K * jumpFactor P
def unitPriceAt (A : D.Dynamics P ε) (C K : ℝ) (n : ℕ) :=
  max 1 (max (fieldPrice P C ε K n) (clusterPrice A C n))

omit [NeZero P.L]
lemma startCost_pos (A : D.Dynamics P ε) (n : ℕ) : 0 < startCost A n := by
  have := clusterTotal_nn A n
  unfold startCost; positivity
lemma unitPriceAt_one (A : D.Dynamics P ε) (C K : ℝ) (n : ℕ) : 1 ≤ unitPriceAt A C K n := le_max_left ..
lemma fieldPrice_le (A : D.Dynamics P ε) (C K : ℝ) (n : ℕ) :
    fieldPrice P C ε K n ≤ unitPriceAt A C K n := le_trans (le_max_left ..) (le_max_right ..)
lemma clusterPrice_le (A : D.Dynamics P ε) (C K : ℝ) (n : ℕ) :
    clusterPrice A C n ≤ unitPriceAt A C K n := le_trans (le_max_right ..) (le_max_right ..)

lemma cluster_pay (A : D.Dynamics P ε) (C K : ℝ) (hn : 2 ≤ n) (hx : x ∈ Conf (Fin n) R3)
    (he : e ∈ groupsAt P x) (hl : 1 < e.card) {a b : ℝ}
    (hb : 0 ≤ b) (ha : a ≤ diameterCap n * b) :
    carryPrice P C ε * (startCost A n * a) ≤ unitPriceAt A C K n *
      weightAtPoints hn Δ x e * b := by
  have hp := carry_pos A C
  have hs := startCost_pos A n
  have ht := points_pos hn Δ hx e
  have hd := diam_pos n
  have h₁ := mul_le_mul_of_nonneg_right (cluster_weight A hn hx he hl)
    (mul_nonneg hd.le hb)
  rw [one_mul] at h₁
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (clusterPrice_le A C K n) ht.le) hb)
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (ha.trans h₁) (mul_pos hp hs).le).trans_eq
    (by unfold clusterPrice; ring)

end
end ConformalPhi4.Point
