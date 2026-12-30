import ConformalPhi4.Point.OddStep
import ConformalPhi4.Point.OddDecay

/-! 在真实的单标记轨道上应用振幅和差分判据。只要求场反号为奇，
不要求标记在块中心，也不要求关于空间坐标的反射对称性。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit.PointCase
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume BMS Dynamics FSp
open Dynamics.Frame
set_option maxHeartbeats 2900000
set_option maxRecDepth 6000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {ν : Law}
  {F : Dynamics.Frame A g m C B} {U : PairPlan P}

def detector (d : PointCase F U ν) (n : ℕ) : A.RealV →ₗ[ℝ] ℝ :=
  d.ctx.integratedProbe d.floor d.lin d.probe .odd (chooseBox d.p d.hp) n

variable (d : PointCase F U ν)

private lemma read_scalar {X : Type} [AddCommGroup X] [Module ℝ X]
    (L : X →ₗ[ℝ] ℝ) (v z : X) (t : ℝ) {a K θ M : ℝ} (ha : 0 < a)
    (hK : 0 ≤ K) (ht : 0 < θ) (hM : 0 ≤ M) (hz : a + K*θ ≤ |L z|)
    (hw : |L (v - t • z)| ≤ K*M) : θ * |t| ≤ M + θ/a * |L v| := by
  rw [map_sub,map_smul,smul_eq_mul,abs_sub_comm] at hw
  have hh := (abs_sub_abs_le_abs_sub (t * L z) (L v)).trans hw
  rw [abs_mul] at hh
  rcases le_total (θ*|t|) M with h₀ | h₀
  · exact h₀.trans (le_add_of_nonneg_right (by positivity))
  have h₁ : |t| * a ≤ |L v| := by
    linarith only [hh,mul_le_mul_of_nonneg_left hz (abs_nonneg t),
      mul_le_mul_of_nonneg_left h₀ hK]
  exact le_add_of_nonneg_of_le hM (by
    rw [div_mul_eq_mul_div,le_div_iff₀ ha,mul_assoc]
    exact mul_le_mul_of_nonneg_left h₁ ht.le)

lemma calibrated_detector :
    ∃ c : ℝ, 0 < c ∧ ∀ n (v : A.RealV) (a : ℝ),
      ε^(1/3:ℝ) * |a| ≤ A.combined (v - a • F.wickVector .linear n).val +
        c * |d.detector n v| := by
  obtain ⟨R,M,a,p,r,hr,⟨s⟩⟩ := d.testSample
  let b := chooseBox d.p d.hp
  let K := costProbe D U C b
  let θ := ε^(1/3:ℝ)
  have hK : 0 ≤ K := costProbe_nn D U d.ctx.cp b
  have hc := p.pos
  have ht : 0 < θ := d.gap.1.width
  have hprice : K ≤ chartPrice D U C d.p := by
    rw [chartPrice,dif_pos d.hp]
    exact le_mul_of_one_le_right hK
      ((le_add_of_nonneg_left (readPrice_pos P .linear).le).trans (le_max_left ..))
  have hlead (n) : a/4 + K*θ ≤ |d.detector n (F.wickVector .linear n)| := by
    have he : d.detector n (F.oddLift n (1,0)) = F.readProbe r d.p d.hp .odd n :=
      d.ctx.odd_probe_eq d.floor d.lin d.probe p.test hr n
    rw [odd_lead] at he
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hprice ht.le)).trans
      ((s.odd.lower n).trans_eq (congrArg abs he.symm))
  refine ⟨θ/(a/4),by positivity,fun n v t => ?_⟩
  let w := v - t • F.wickVector .linear n
  have h : |d.detector n w| ≤ K * A.combined w.val :=
    d.ctx.integrated_bound d.floor d.lin d.probe .odd b n w
  have hb := read_scalar (X := A.RealV) (d.detector n) v (F.wickVector .linear n) t
    (show 0 < a/4 by positivity) hK ht (combined_nn w.val) (hlead n) h
  with_reducible exact hb

def errorSize (F : Dynamics.Frame A g m C B) (v : ℕ → A.RealV) (a : ℕ → ℝ) (n : ℕ) :=
  A.combined (v n - a n • F.wickVector .linear n).val

variable {v : ℕ → A.RealV}
  (hv : ∀ n, oddMark (v n)) (hs : ∀ n, v (n+1) = F.freeR n (v n))

include d hv hs in
lemma odd_orbit :
    ∃ a : ℕ → ℝ, a 0 = 0 ∧
      Point.OddOrbit (Wick.rate P.L ε .linear) (pointLoss P B ε)
        (columnPrice P C B .linear * ε) (ε^(1/3:ℝ)) a (errorSize F v a) := by
  choose step hb he using fun n => F.odd_split d.wide n (v n) (hv n)
  let a : ℕ → ℝ := Nat.rec 0 step
  refine ⟨a,rfl,d.gap.1,fun _ => combined_nn _,fun i => hb i (a i),fun i => ?_⟩
  unfold errorSize
  rw [hs i]
  exact he i (a i)

lemma size_from_error (F : Dynamics.Frame A g m C B) (v : ℕ → A.RealV)
    (a : ℕ → ℝ) (n : ℕ) :
    A.combined (v n).val ≤ errorSize F v a n + |a n| * readPrice P .linear := by
  let z := F.wickVector .linear n
  have h := combined_add (v n - a n • z).val (a n • z).val
  have hz : v n - a n • z + a n • z = v n := by
    have e := sub_add_cancel (v n) (a n • z)
    with_reducible exact e
  rw [← Submodule.coe_add,hz,Submodule.coe_smul_of_tower,
    combined_smul,Real.norm_eq_abs] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (F.vector_cost n .linear)
    (abs_nonneg _)))

include hv hs in
theorem fast_decay {K : ℝ} (hK : 0 ≤ K)
    (hdet : ∀ i, |d.detector i (v i)| ≤ K * (Wick.rate P.L ε .linear / 2)^i)
    (i : ℕ) :
    A.combined (v i).val ≤ (1 + readPrice P .linear) *
      (pointRem P ε ^ i * A.combined (v 0).val) := by
  obtain ⟨a,h0,o⟩ := d.odd_orbit hv hs
  obtain ⟨c,hc,ht⟩ := d.calibrated_detector
  have h (n : ℕ) : ε^(1/3:ℝ) * |a n| ≤ errorSize F v a n +
      c*K * (Wick.rate P.L ε .linear / 2)^n :=
    (ht n (v n) (a n)).trans (add_le_add le_rfl
      ((mul_le_mul_of_nonneg_left (hdet n) hc.le).trans_eq (mul_assoc ..).symm))
  obtain ⟨hr,ha⟩ := o.fast (mul_nonneg hc.le hK) h i
  have hz : errorSize F v a 0 = A.combined (v 0).val := by simp [errorSize,h0]
  have hq := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (add_nonneg o.gap.hn o.gap.dn) d.gap.2 i) (o.nn 0)
  rw [hz] at hq hr ha
  refine (size_from_error F v a i).trans ?_
  rw [add_mul,one_mul,mul_comm (readPrice _ _)]
  exact add_le_add (hr.trans hq)
    (mul_le_mul_of_nonneg_right (ha.trans hq) (readPrice_pos _ _).le)

include hv hs in
theorem amplitude_bound {K R : ℝ} (hK : 0 ≤ K) (hR : A.combined (v 0).val ≤ R)
    (hdet : ∀ i, |d.detector i (v i)| ≤ K * (Wick.rate P.L ε .linear)^i)
    {c : ℝ} (hc : 0 < c)
    (ht : ∀ n (w : A.RealV) (t : ℝ), ε^(1/3:ℝ) * |t| ≤
      A.combined (w - t • F.wickVector .linear n).val + c * |d.detector n w|)
    (i : ℕ) :
    A.combined (v i).val ≤ (R + 2*(c*K) +
        (R+3*(c*K))/ε^(1/3:ℝ) * readPrice P .linear) * (Wick.rate P.L ε .linear)^i := by
  obtain ⟨a,h0,o⟩ := d.odd_orbit hv hs
  have h (n : ℕ) : ε^(1/3:ℝ) * |a n| ≤ errorSize F v a n +
      c*K * (Wick.rate P.L ε .linear)^n :=
    (ht n (v n) (a n)).trans (add_le_add le_rfl
      ((mul_le_mul_of_nonneg_left (hdet n) hc.le).trans_eq (mul_assoc ..).symm))
  have hp := o.gap.pos
  have hq := half_le_self hp.le
  have ha := o.control (mul_nonneg hc.le hK) hq h i
  have hr := o.rest_bound (mul_nonneg hc.le hK) hq h i
  have hz : errorSize F v a 0 ≤ R := by simpa [errorSize,h0] using hR
  have hw := o.gap.width
  have hu := (readPrice_pos P .linear).le
  refine (size_from_error F v a i).trans ?_
  rw [add_mul,mul_right_comm _ (readPrice _ _)]
  exact add_le_add (hr.trans (by gcongr)) (mul_le_mul_of_nonneg_right
    (ha.trans (by gcongr)) hu)

end
end ConformalPhi4.Limit.PointCase
