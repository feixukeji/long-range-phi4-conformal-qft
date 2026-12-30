import ConformalPhi4.Point.MovingCompare

/-! 只需每个固定裸点对有一个有限的测试球。快方向判据消去依赖于点的常数。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit.PointCase
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume BMS Dynamics FSp
open Dynamics.Frame
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {ν : Law}
  {F : Dynamics.Frame A g m C B} {U : PairPlan P}
  {z y : R3} {v w : A.RealV}

def Arrived (F : Dynamics.Frame A g m C B) (n : ℕ) (z : R3) (v : A.RealV) :=
  ∃ (b : Tiling.Blk) (u : MovingPath F b z.ofLp), v.val.val = (u.v n).value.val

variable (d : PointCase F U ν) {n : ℕ}

lemma arrived_read (h : Arrived F n z v) (x : R3) :
    atSourcePoint A g m d.lin n 1 d.p (chooseBox d.p d.hp) (x-position P n z) v =
      d.atOrigin n x := by
  let b := chooseBox d.p d.hp
  let u := x - position P n z
  have ht := Initial.recenter_test b.bounded u
  obtain ⟨_,p,ep⟩ := h
  have ha := moving_at d.toWardCase p ht.bounded.compact (ht.encloses b.radius) 1 v ep
  have he := field_at d.ready d.positive d.ctx (d.data.law n 1) b.bounded b.radius
    (F.oddTrack 0 (1,0)).v (odd_start F) x
  refine ha.trans (Eq.trans ?_ he.symm)
  apply congrArg (limUnder atTop)
  funext q
  have hv := translate_sample P.odd.pos (d.data.law n 1 q) g m d.hp u
    (fun φ => (φ : E3 → ℝ) z.ofLp) (ev_meas_at _)
  have hp := pow_pos (zero_lt_one.trans P.L1) n
  have hp' : z.ofLp + (P.L:ℝ)^n • u.ofLp = barePoint ((P.L:ℝ)^n) x := by
    change z.ofLp + (P.L:ℝ)^n • (x.ofLp - ((P.L:ℝ)^n)⁻¹ • z.ofLp) = (P.L:ℝ)^n • x.ofLp
    rw [smul_sub,smul_inv_smul₀ hp.ne']; abel
  simp only [Function.comp_def,translate_apply,hp'] at hv
  exact hv

lemma arrived_eq (h : Arrived F n z v) :
    Integrable (fun x => Initial.probeMean A d.p n (x-position P n z) * d.atOrigin n x) ∧
    d.detector n v = ∫ x, Initial.probeMean A d.p n (x-position P n z) * d.atOrigin n x := by
  let G := scalarProbe A g m d.lin .odd (chooseBox d.p d.hp) n v
  have hi : Integrable G := d.ctx.scalar_integrable d.floor d.lin d.probe .odd _ n v
  have he (x) : G (x-position P n z) =
      Initial.probeMean A d.p n (x-position P n z) * d.atOrigin n x := by
    unfold G scalarProbe
    rw [d.arrived_read h]; rfl
  simp_rw [← he]
  exact ⟨hi.comp_sub_right _,(integral_sub_right_eq_self G _).symm⟩

theorem arrived_diff (hz : Arrived F n z v) (hy : Arrived F n y w)
    {t : Test} (ht : HasCompactSupport t)
    (ht' : ∀ x, t x = Initial.probeMean A (trDiff (position P n z) (position P n y) d.p) n x) :
    d.detector n (v-w) = ‖position P n z - position P n y‖ *
      (response (d.data.vol n 1) d.p t / ((P.L:ℝ)^n)^(scalingDimension ε)) := by
  let b := chooseBox d.p d.hp
  have he : response (d.data.vol n 1) d.p t =
      ((P.L:ℝ)^n)^(scalingDimension ε) * ∫ x, t x * d.atOrigin n x :=
    field_integral d.ready d.positive d.ctx (d.data.law n 1) (d.data.witness n 1)
      (d.data.first n 1).1 (d.data.first n 1).2 b.bounded b.radius
        (F.oddTrack 0 (1,0)).v (odd_start F) ht
  obtain ⟨hi,hi'⟩ := d.arrived_eq hz
  obtain ⟨hj,hj'⟩ := d.arrived_eq hy
  have hp := Real.rpow_pos_of_pos (pow_pos (zero_lt_one.trans P.L1) n) (scalingDimension ε)
  have hl : d.detector n (v-w) = d.detector n v - d.detector n w :=
    (d.detector n).map_sub v w
  rw [hl,hi',hj',he,mul_div_cancel_left₀ _ hp.ne',← integral_sub hi hj,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [← sub_mul,probe_motion,ht',mul_assoc]

theorem arrived_displacement (z y : R3) :
    ∃ K ≥ (0:ℝ), ∀ (n : ℕ) {v w : A.RealV},
      Arrived F n z v → Arrived F n y w →
      |d.detector n (v-w)| ≤ ‖z-y‖ * K * (Wick.rate P.L ε .linear / P.L)^n := by
  let b := max ‖z‖ ‖y‖
  have hb : 0 ≤ b := (norm_nonneg _).trans (le_max_left ..)
  have h (n : ℕ) (x : R3) (hx : ‖x‖ ≤ b) : ‖position P n x‖ ≤ b := by
    have ht := one_le_pow₀ P.L1.le (n := n)
    have hp := zero_lt_one.trans_le ht
    rw [position,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ ht)).trans hx
  obtain ⟨R,M,hM,ht⟩ := trDiff_bounded d.hp hb
  let S := chooseBox d.p d.hp
  have hf : BoundedTest S.R S.M d.p := S.bounded
  let M' := Initial.amplitudeBound D P M
  obtain ⟨K,hK,hb⟩ := d.data.moments.bounds (max S.R (R+P.L)) (S.M+M')
    (add_nonneg hf.2.1 (Initial.amplitude_nonneg _ _ hM))
  obtain ⟨_,_,h₀⟩ := d.data.moments.bounds S.R S.M hf.2.1
  refine ⟨K+K,by positivity,fun n {v w} hz hy => ?_⟩
  obtain ⟨t,he,ht'⟩ := test_probe A (ht _ _ (h n z (le_max_left ..)) (h n y (le_max_right ..))) n
  have hp : Abstract.HasExp (d.data.vol n 1) := d.data.moments.limit.1 (n,1)
  have hr : |response (d.data.vol n 1) d.p t| ≤ K+K :=
    (paired_bound hp d.hp ht'.compact ((h₀ _ hf).2 n 1).1).trans
      (add_le_add ((hb _ (bounded_line hf ht' (by norm_num))).2 n 1).2
        ((hb _ (bounded_line hf ht' (by norm_num))).2 n 1).2)
  rw [d.arrived_diff hz hy ht'.compact he,field_factor]
  have hpos : 0 < Wick.rate P.L ε .linear := d.gap.1.pos
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (norm_nonneg _))
    (by positivity)

theorem arrived_half (z y : R3) :
    ∃ K ≥ (0:ℝ), ∀ (n : ℕ) {v w : A.RealV}, Arrived F n z v → Arrived F n y w →
      |d.detector n (v-w)| ≤ K * (Wick.rate P.L ε .linear / 2)^n := by
  obtain ⟨K,hK,h⟩ := d.arrived_displacement z y
  have hp : 0 < Wick.rate P.L ε .linear := d.gap.1.pos
  have hL : (2:ℝ) ≤ P.L := by exact_mod_cast (show 2 ≤ P.L by have := P.L180; omega)
  refine ⟨‖z-y‖ * K,by positivity,fun n {_ _} hv hw => (h n hv hw).trans ?_⟩
  gcongr

end
end ConformalPhi4.Limit.PointCase
