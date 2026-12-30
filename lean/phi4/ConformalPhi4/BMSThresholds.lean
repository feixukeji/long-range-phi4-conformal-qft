import ConformalPhi4.BMSUniformEnergy

/-! 在 ε 以前选定 ϱ、a₀。高门限项与幅度项分别分配 1/16。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.BMS
open Flow Flow.FC Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt
noncomputable section

abbrev Hcost : ℝ := 5 * 247^3

def qTail (n l r : ℝ) := 2*n * Real.exp (-(l/2*r^2))
def pTail (n l r : ℝ) := 48/l^3 * qTail n l r
def uTail (n l r : ℝ) := 2*qTail n l r/l + pTail n l r
def highTail (L n l g r : ℝ) :=
  g * uTail n l r * L^6 +
    Hcost * (18 * L^3 / (r^2*l) + 9 * (L^3/r^2) * uTail n l r * L^6)
def ampTail (L c a : ℝ) := Hcost * (32 * L^6 / (a^4*c^4/2))

theorem highTail_zero (L n g : ℝ) {l : ℝ} (hl : 0 < l) :
    Tendsto (highTail L n l g) atTop (𝓝 0) := by
  have ht : Tendsto (fun r : ℝ => r^2) atTop atTop := tendsto_pow_atTop (by decide)
  have hq : Tendsto (qTail n l) atTop (𝓝 0) := by
    simpa [Function.comp_def] using!
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (ht.const_mul_atTop (half_pos hl))).const_mul (2*n)
  have hu : Tendsto (uTail n l) atTop (𝓝 0) := by
    simpa using! ((hq.const_mul 2).div_const l).add (hq.const_mul (48/l^3))
  have h₁ := (tendsto_const_nhds (x := 18*L^3)).div_atTop (ht.atTop_mul_const hl)
  have h₂ := (tendsto_const_nhds (x := L^3)).div_atTop ht
  simpa using! ((hu.const_mul g).mul_const (L^6)).add
    ((h₁.add (((h₂.const_mul 9).mul hu).mul_const (L^6))).const_mul Hcost)

theorem ampTail_zero (L : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (ampTail L c) atTop (𝓝 0) := by
  have ht : Tendsto (fun a : ℝ => a^4 * c^4 / 2) atTop atTop := by
    simp only [div_eq_mul_inv]
    exact ((tendsto_pow_atTop (by decide)).atTop_mul_const (pow_pos hc _)).atTop_mul_const (by norm_num)
  simpa using! ((tendsto_const_nhds (x := 32*L^6)).div_atTop ht).const_mul Hcost

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}

structure Thresholds (P : Plan N) where
  r : ℝ
  a : ℝ
  r1 : 1 ≤ r
  ap : 0 < a
  tail : highTail P.L (nw 8) P.floorLam P.costG r ≤ 1/16
  amp : ampTail P.L P.c a ≤ 1/16
  ample : 2 * (CB P.L 6 * r) ≤ a

theorem Plan.thresholds (P : Plan N) : Nonempty (Thresholds P) := by
  have h := (highTail_zero P.L (nw 8) P.costG P.floor_pos).eventually_le_const
    (by norm_num : (0:ℝ) < 1/16)
  obtain ⟨r,hr,ht⟩ := ((eventually_ge_atTop (1:ℝ)).and h).exists
  have h' := (ampTail_zero P.L P.cp).eventually_le_const (by norm_num : (0:ℝ) < 1/16)
  obtain ⟨a,ha,hb,hc⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((eventually_ge_atTop (2*(CB P.L 6*r))).and h')).exists
  exact ⟨⟨r,a,hr,ha,ht,hc,hb⟩⟩

namespace Thresholds
variable (B : Thresholds P) (S : Stage P e)

abbrev data := S.sd B.r B.a B.r1

theorem hAm : 2 * (CB (B.data S).L (B.data S).N * (B.data S).ϱ) ≤ (B.data S).Am :=
  B.ample.trans (le_mul_of_one_le_right B.ap.le (le_trans (by norm_num) S.width))

theorem amp_eq :
    (B.data S).Am ^ 4 * (S.gbar/2) = B.a^4 * P.c^4 / 2 := by
  rw [← mul_div_assoc]
  exact congrArg (· / 2) (amplitude_fourth S.pos B.a P.c)

theorem q_le : qϱ (B.data S) ≤ qTail (nw 8) P.floorLam B.r := by
  have hl := S.lam_lower B.r B.a B.r1
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hl (by norm_num : (0:ℝ) ≤ 2))
      (sq_nonneg B.r)))) (mul_nonneg (by norm_num) (nw_pos 8).le)

theorem p_le : p2 (B.data S) ≤ pTail (nw 8) P.floorLam B.r := by
  have hl := S.lam_lower B.r B.a B.r1
  exact mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (pow_pos P.floor_pos 3)
    (pow_le_pow_left₀ P.floor_pos.le hl 3)) (B.q_le S) (qϱ_pos (s := B.data S)).le
    (div_nonneg (by norm_num) (pow_pos P.floor_pos _).le)

theorem u_le : 2*qϱ (B.data S) / lam (B.data S) + p2 (B.data S) ≤
    uTail (nw 8) P.floorLam B.r := by
  have hq := qϱ_pos (s := B.data S)
  exact add_le_add (div_le_div₀
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hq.le.trans (B.q_le S)))
    (mul_le_mul_of_nonneg_left (B.q_le S) (by norm_num)) P.floor_pos
    (S.lam_lower B.r B.a B.r1)) (B.p_le S)

theorem geom_small : Hcost * (((B.data S).L:ℝ)^3)⁻¹ ≤ 1/16 := by
  change Hcost * ((P.L:ℝ)^3)⁻¹ ≤ _
  rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos (zero_lt_one.trans P.L1) 3)]
  have hs := pow_le_pow_left₀ (by norm_num) P.large 3
  unfold Hcost
  linarith

end Thresholds
end
end ConformalPhi4.BMS
