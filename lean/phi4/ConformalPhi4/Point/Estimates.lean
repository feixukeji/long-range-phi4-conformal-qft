import ConformalPhi4.Point.ActualBounds

/-! §7 point。裸尺度上的最近邻乘积界及同一常数的单点移动界。
剩下的情形是移动量已有固定下界，且最近邻仍在起始的有限范围内。
此时三角不等式已足够。 -/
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

def rangeFactor (n : ℕ) (δ : ℝ) :=
  (1 + ((2:ℝ)^δ)^n) * (4*diameterCap n)^gainPower

lemma range_one (n : ℕ) (δ : ℝ) : 1 ≤ rangeFactor n δ :=
  one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity))
    (Real.one_le_rpow (one_le_mul_of_one_le_of_one_le (by norm_num) (diam_one _)) gain_pos.le)

lemma change_cost (hs : Shift hn x z i) {δ : ℝ} (hδ : 0 ≤ δ) :
    weightAtPoints hn δ z univ ≤ ((2:ℝ)^δ)^n * weightAtPoints hn δ x univ := by
  have hh (j) : neighborDistance hn z j^(-δ) ≤
      (2:ℝ)^δ * neighborDistance hn x j ^ (-δ) := by
    have hx := near_pos hn hs.conf j
    have hz := near_pos hn hs.shifted_conf j
    have hl := Real.rpow_le_rpow hx.le (hs.shift_near j) hδ
    rw [Real.mul_rpow zero_le_two hz.le] at hl
    rw [Real.rpow_neg hx.le,Real.rpow_neg hz.le,← div_eq_mul_inv,
      le_div_iff₀ (by positivity),inv_mul_le_iff₀ (by positivity),mul_comm]
    exact hl
  have hp := prod_le_prod (s := univ)
    (fun j _ => Real.rpow_nonneg (near_pos hn hs.shifted_conf j).le (-δ)) (fun j _ => hh j)
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at hp
  exact hp

lemma crowded_cost (hs : Shift hn x z i) (hu : 1/4 ≤ ‖z i‖)
    (hr : neighborDistance hn x i ≤ diameterCap n) :
    1 ≤ (4*diameterCap n)^gainPower * (‖z i‖/neighborDistance hn x i)^gainPower := by
  have hR := near_pos hn hs.conf i
  have hp := diam_pos n
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  apply Real.one_le_rpow _ gain_pos.le
  rw [← mul_div_assoc,one_le_div hR]
  nlinarith

lemma density_raise (hn : 2 ≤ n) (x : Fin n → R3) (hx : x ∈ Conf (Fin n) R3) (δ : ℝ)
    {a : ℝ} (ha : 0 ≤ a) :
    densityBound hn δ a x ≤ densityBound hn δ (a * rangeFactor n δ) x :=
  mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ha (range_one ..)) (points_pos hn δ hx _).le

lemma crowded (hs : Shift hn x z i) (hu : 1/4 ≤ ‖z i‖)
    (hr : neighborDistance hn x i ≤ diameterCap n) {δ L c f : ℝ} (hδ : 0 ≤ δ) (hL : 0 ≤ L)
    (hc : |c| ≤ densityBound hn δ L x) (hf : |f| ≤ densityBound hn δ L z) :
    |c-f| ≤ densityBound hn δ (L * rangeFactor n δ) x *
      (‖z i‖/neighborDistance hn x i)^gainPower := by
  have hh := hf.trans (mul_le_mul_of_nonneg_left (change_cost hs hδ) hL)
  have hp := points_pos hn δ hs.conf univ
  let T := L * (1 + ((2:ℝ)^δ)^n) * weightAtPoints hn δ x univ
  have ht : |c-f| ≤ T := by
    refine (abs_sub c f).trans ((add_le_add hc hh).trans_eq ?_)
    change L * weightAtPoints hn δ x univ + _ = _
    unfold T; ring
  have ht' : 0 ≤ T := (abs_nonneg _).trans ht
  refine ht.trans ((le_mul_of_one_le_right ht' (crowded_cost hs hu hr)).trans_eq ?_)
  unfold T weightAtPoints densityBound rangeFactor
  ring

namespace Paths
variable (V : Paths F K)
include V d in
theorem bare_estimates : BareBounds d.data := by
  intro n hn _
  obtain ⟨L,hL,h⟩ := prices_exist d n
  let a := L * unitPriceAt A C K n ^ n
  have ha : 0 < a := mul_pos hL (pow_pos (zero_lt_one.trans_le (unitPriceAt_one ..)) _)
  refine ⟨a * rangeFactor n Δ,mul_pos ha (zero_lt_one.trans_le (range_one ..)),gainPower,gain_pos,?_⟩
  intro k x hx i hi
  have h₀ := V.basic_bound d hL h hn hx k
  have h₁ := density_raise hn x hx Δ ha.le
  refine ⟨h₀.trans h₁,?_⟩
  intro z hz hu
  have hs : Shift hn x z i := ⟨hx,hi,hz,hu⟩
  rcases (norm_nonneg (z i)).eq_or_lt with hzero|hp
  · have he : z = x := funext fun j => by
      by_cases he : j = i
      · rw [he,hi,norm_eq_zero.mp hzero.symm]
      exact hz j he
    rw [he,sub_self,abs_zero]
    exact mul_nonneg ((abs_nonneg _).trans (h₀.trans h₁))
      (Real.rpow_nonneg (div_nonneg (norm_nonneg _) (near_pos hn hx i).le) _)
  have h₂ := mul_le_mul_of_nonneg_right h₁
    (Real.rpow_nonneg (div_nonneg hp.le (near_pos hn hx i).le) gainPower)
  rcases lt_or_ge ‖z i‖ (1/4) with hl|hl
  · exact (V.local_bound d hs hp hL h hl k).trans h₂
  rcases lt_or_ge (diameterCap n) (neighborDistance hn x i) with hr|hr
  · exact (V.remote_bound d hs hp hL h hl hr k).trans h₂
  exact crowded hs hl hr (by linarith [Initial.dim_lower A] : 0 ≤ Δ) ha.le h₀
    (V.basic_bound d hL h hn hs.shifted_conf k)

end Paths

omit [NeZero P.L] in
include d in
theorem bare_bounds (h : Limit.TrialRoom D P ε) : BareBounds d.data := by
  letI : NeZero P.L := ⟨P.odd.pos.ne'⟩
  obtain ⟨_,⟨V⟩⟩ := paths_exist d h
  exact V.bare_estimates d

end
end ConformalPhi4.Point
