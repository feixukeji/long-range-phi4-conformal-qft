import ConformalPhi4.Point.OddRead
import ConformalPhi4.Point.ProbeMotion

/-! 在同一裸块内任取两点。观测坐标中的位移为原位移除以 L^n。
利用平移恒等式，先对探针权作差，再用带源场的一阶矩识别。 -/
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

def position (P : Plan N) (n : ℕ) (z : R3) : R3 := ((P.L:ℝ)^n)⁻¹ • z

def OnSite (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (z : R3) (v : A.RealV) : Prop :=
  z.ofLp ∈ cube Δ₀.pos ∧ v.val.val =
    Initial.propagate A g m 0 0 (wickData A g m 0 Δ₀ z.ofLp .linear) n

variable (d : PointCase F U ν) {n : ℕ}

def atOrigin (d : PointCase F U ν) (n : ℕ) (x : R3) :=
  Frame.atPoint A g m (chooseBox d.p d.hp).r d.p d.hp (F.oddTrack 0 (1,0)).v n 1 x

lemma displaced_read (h : OnSite A g m n z v) (x : R3) :
    atSourcePoint A g m d.lin n 1 d.p (chooseBox d.p d.hp) (x-position P n z) v =
      d.atOrigin n x := by
  let b := chooseBox d.p d.hp
  let u := x - position P n z
  have ht := Initial.recenter_test b.bounded u
  have ha := field_at_center d.ready d.positive d.ctx (d.data.law n 1) h.1
    ht.bounded.compact (ht.encloses b.radius) v h.2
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

lemma detector_eq (h : OnSite A g m n z v) :
    Integrable (fun x => Initial.probeMean A d.p n (x-position P n z) * d.atOrigin n x) ∧
    d.detector n v = ∫ x, Initial.probeMean A d.p n (x-position P n z) * d.atOrigin n x := by
  let G := scalarProbe A g m d.lin .odd (chooseBox d.p d.hp) n v
  have hi : Integrable G := d.ctx.scalar_integrable d.floor d.lin d.probe .odd _ n v
  have he (x) : G (x-position P n z) =
      Initial.probeMean A d.p n (x-position P n z) * d.atOrigin n x := by
    unfold G scalarProbe
    rw [d.displaced_read h]; rfl
  simp_rw [← he]
  exact ⟨hi.comp_sub_right _,(integral_sub_right_eq_self G _).symm⟩

theorem detector_diff (hz : OnSite A g m n z v) (hy : OnSite A g m n y w)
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
  obtain ⟨hi,hi'⟩ := d.detector_eq hz
  obtain ⟨hj,hj'⟩ := d.detector_eq hy
  have hp := Real.rpow_pos_of_pos (pow_pos (zero_lt_one.trans P.L1) n) (scalingDimension ε)
  have hl : d.detector n (v-w) = d.detector n v - d.detector n w :=
    (d.detector n).map_sub v w
  rw [hl,hi',hj',he,mul_div_cancel_left₀ _ hp.ne',← integral_sub hi hj,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [← sub_mul,probe_motion,ht',mul_assoc]

end
end ConformalPhi4.Limit.PointCase
