import ConformalPhi4.Point.Displaced

/-! 任意两点的探针读数之差多一个 L^{-n}，常数对裸块内的位置一致。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit.PointCase
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume BMS Dynamics FSp
open Dynamics.Frame
set_option maxHeartbeats 1700000
set_option maxRecDepth 6000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {ν : Law}
  {F : Dynamics.Frame A g m C B} {U : PairPlan P}

lemma position_bound (P : Plan N) : ∃ K ≥ (0:ℝ), ∀ (n : ℕ) (z : R3),
    z.ofLp ∈ cube Δ₀.pos → ‖position P n z‖ ≤ K := by
  have hc : IsCompact (cube Δ₀.pos) := isCompact_Icc
  obtain ⟨K,h⟩ := hc.exists_bound_of_continuousOn euclid.continuous.continuousOn
  refine ⟨K,(norm_nonneg _).trans (h 0 Projection.origin_cube),fun n z hz => ?_⟩
  have ht := one_le_pow₀ P.L1.le (n := n)
  have hp := zero_lt_one.trans_le ht
  rw [position,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ ht)).trans (h _ hz)

lemma field_factor (P : Plan N) (ε : ℝ) (n : ℕ) (z y : R3) (x : ℝ) :
    |‖position P n z - position P n y‖ *
      (x / ((P.L:ℝ)^n)^(scalingDimension ε))| =
    ‖z-y‖ * |x| * (Wick.rate P.L ε .linear / P.L)^n := by
  have hp := zero_lt_one.trans P.L1
  rw [position,position,← smul_sub,norm_smul,Real.norm_of_nonneg
    (inv_pos.mpr (pow_pos hp n)).le,abs_mul,abs_of_nonneg (by positivity :
      0 ≤ ((P.L:ℝ)^n)⁻¹ * ‖z-y‖),abs_div,abs_of_pos (Real.rpow_pos_of_pos (pow_pos hp n) _),
    (rates P ε).1,Abstract.shell,div_pow,Real.rpow_neg hp.le,inv_pow,
    ← Real.rpow_mul_natCast hp.le,mul_comm (scalingDimension ε),Real.rpow_natCast_mul hp.le]
  simp only [div_eq_mul_inv]; ring

variable (d : PointCase F U ν)

theorem displacement :
    ∃ K ≥ (0:ℝ), ∀ (n : ℕ) {z y : R3} {v w : A.RealV},
      OnSite A g m n z v → OnSite A g m n y w →
      |d.detector n (v-w)| ≤ ‖z-y‖ * K * (Wick.rate P.L ε .linear / P.L)^n := by
  obtain ⟨b,hb,h⟩ := position_bound P
  obtain ⟨R,M,hM,ht⟩ := trDiff_bounded d.hp hb
  let S := chooseBox d.p d.hp
  have hf : BoundedTest S.R S.M d.p := S.bounded
  let M' := Initial.amplitudeBound D P M
  obtain ⟨K,hK,hb⟩ := d.data.moments.bounds (max S.R (R+P.L)) (S.M+M')
    (add_nonneg hf.2.1 (Initial.amplitude_nonneg _ _ hM))
  obtain ⟨_,_,h₀⟩ := d.data.moments.bounds S.R S.M hf.2.1
  refine ⟨K+K,by positivity,fun n {z y v w} hz hy => ?_⟩
  obtain ⟨t,he,ht'⟩ := test_probe A (ht _ _ (h n z hz.1) (h n y hy.1)) n
  have hp : Abstract.HasExp (d.data.vol n 1) := d.data.moments.limit.1 (n,1)
  have hr : |response (d.data.vol n 1) d.p t| ≤ K+K :=
    (paired_bound hp d.hp ht'.compact ((h₀ _ hf).2 n 1).1).trans
      (add_le_add ((hb _ (bounded_line hf ht' (by norm_num))).2 n 1).2
        ((hb _ (bounded_line hf ht' (by norm_num))).2 n 1).2)
  rw [d.detector_diff hz hy ht'.compact he,field_factor]
  have hpos : 0 < Wick.rate P.L ε .linear := d.gap.1.pos
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (norm_nonneg _))
    (by positivity)

theorem detector_half :
    ∃ K ≥ (0:ℝ), ∀ (n : ℕ) {z y : R3} {v w : A.RealV},
      OnSite A g m n z v → OnSite A g m n y w →
      |d.detector n (v-w)| ≤ ‖z-y‖ * K * (Wick.rate P.L ε .linear / 2)^n := by
  obtain ⟨K,hK,h⟩ := d.displacement
  have hp : 0 < Wick.rate P.L ε .linear := d.gap.1.pos
  have hL : (2:ℝ) ≤ P.L := by exact_mod_cast (show 2 ≤ P.L by have := P.L180; omega)
  refine ⟨K,hK,fun n {_ _ _ _} hv hw => (h n hv hw).trans ?_⟩
  gcongr

end
end ConformalPhi4.Limit.PointCase
