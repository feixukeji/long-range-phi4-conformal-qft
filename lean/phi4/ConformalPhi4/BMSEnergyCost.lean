import ConformalPhi4.BMSRegCost

/-! 正则门限、幅度门限、几何项与 ε 小量四部分分别控制 κκ。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.BMS
open Flow Flow.FC Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt
noncomputable section

private def smallCost (L A lo c d r p e : ℝ) :=
  (12 * e^(1/8:ℝ) + 16 * (A*e) * c^4 + 2*(A*e) + (A^2/lo*e + A*e) +
    2*(A*e)*(d*r^4) + 2*(A*e)*d*p)*L^6

private theorem smallCost_limit (L A lo c d r p : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), smallCost L A lo c d r p e ≤ 1/16 := by
  have hc : ContinuousAt (smallCost L A lo c d r p) 0 := by
    unfold smallCost
    have h := Real.continuousAt_rpow_const (0:ℝ) (1/8:ℝ) (Or.inr (by norm_num))
    fun_prop
  have h0 : smallCost L A lo c d r p 0 = 0 := by
    simp [smallCost]
  exact (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually_le_const (by rw [h0]; norm_num)

private theorem add_costs (L h X Y Z U V W T : ℝ)
    (ha : (X+Z)*L^6 ≤ 1/16) (hb : Y*L^6+h*(U+V) ≤ 1/16)
    (hc : h*W ≤ 1/16) (hd : h*T ≤ 1/16) :
    (X+(Y+Z))*L^6 + h*(U+V+W+T) ≤ 1/4 := by linarith

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}

namespace Thresholds
variable (B : Thresholds P)

def SmallCost (e : ℝ) := smallCost P.L P.coeff N.lo B.cost1 (cost4 P) B.r
      (pTail (nw 8) P.floorLam B.r) e ≤ 1/16

theorem eventually_cost : ∀ᶠ e in 𝓝[>] 0, B.SmallCost e :=
  smallCost_limit _ _ _ _ _ _ _

variable (S : Stage P e)

theorem tail_cost :
    cg 0 (K0 (B.data S)) * (2*qϱ (B.data S)/lam (B.data S) + p2 (B.data S)) * (P.L:ℝ)^6 +
      Hcost * (18 * (P.L:ℝ)^3 / (B.r^2*lam (B.data S)) +
        9*((P.L:ℝ)^3/B.r^2)*(2*qϱ (B.data S)/lam (B.data S) + p2 (B.data S))*(P.L:ℝ)^6) ≤ 1/16 := by
  have hl := S.lam_lower B.r B.a B.r1
  have hcg := S.cg_upper B.r B.a B.r1
  have hr := zero_lt_one.trans_le B.r1
  have hn : 0 ≤ 2*qϱ (B.data S)/lam (B.data S) + p2 (B.data S) :=
    add_nonneg (div_nonneg (mul_nonneg (by norm_num) (qϱ_pos (s := B.data S)).le)
      (lam_pos (s := B.data S)).le) (p2_pos (s := B.data S)).le
  have hu := B.u_le S
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul hcg hu hn P.costG_nn) (by positivity)) (mul_le_mul_of_nonneg_left (add_le_add
      (div_le_div_of_nonneg_left (by positivity) (mul_pos (pow_pos hr 2) P.floor_pos)
        (mul_le_mul_of_nonneg_left hl (sq_nonneg _))) (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hu (by positivity)) (by positivity))) (by norm_num [Hcost]))) B.tail

theorem ratio_cost :
    (P.coeff*e)^2/(2*(S.gbar/2)) ≤ P.coeff^2/N.lo*e := by
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine (div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos N.lo_pos S.sm.range.1) S.lower).trans_eq ?_
  have hl := N.lo_pos
  have he := S.sm.range.1
  field_simp

theorem low_cost (h : B.SmallCost e) (v : VB (B.data S)) (ha : v.A₀ = P.coeff*e)
    (hb : v.β = e^(1/8:ℝ)) (hg : v.g₀ = S.gbar/2) :
    (c3 v + 2*v.A₀*c4 (B.data S)*p2 (B.data S))*(P.L:ℝ)^6 ≤ 1/16 := by
  have hp := P.coeff_pos
  have he := S.sm.range.1
  have hc : 0 ≤ c4 (B.data S) := c4_nonneg
  rw [B.c4_eq S] at hc
  rw [c3, ha,hb,hg,B.c1_eq,B.c4_eq]
  refine le_trans (mul_le_mul_of_nonneg_right (add_le_add
    (add_le_add (add_le_add le_rfl (add_le_add (ratio_cost S) le_rfl)) le_rfl)
    (mul_le_mul_of_nonneg_left (B.p_le S) (by positivity))) (by positivity)) h

theorem hκ (h : B.SmallCost e) (v : VB (B.data S)) (ha : v.A₀ = P.coeff*e)
    (hb : v.β = e^(1/8:ℝ)) (hg : v.g₀ = S.gbar/2) :
    κκ v ≤ 1/4 := by
  have hw : Hcost * (32*(P.L:ℝ)^6/((B.data S).Am^4*v.g₀)) ≤ 1/16 := by
    rw [hg,B.amp_eq S]
    exact B.amp
  unfold κκ kq
  exact add_costs _ _ _ _ _ _ _ _ _ (B.low_cost S h v ha hb hg) (B.tail_cost S) hw (B.geom_small S)

end Thresholds

theorem exists_SMw {s : SD} (v : VB s) : ∃ η mw, SMw v η mw := by
  obtain ⟨η,mw,hη,hm,h₁,hh⟩ := exists_width_budget v.A₀ (c4 s) (lam s) (qϱ s)
    s.ϱ s.L (s1 s) (A0_nonneg v) c4_nonneg lam_pos qϱ_pos.le
  exact ⟨η,mw,hm,h₁,hη,hh⟩

end
end ConformalPhi4.BMS
