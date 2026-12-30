import ConformalPhi4.Point.FieldRead
import ConformalPhi4.Limit.Result

/-! 用同一个标定读数测量线性插入。在所有紫外深度上，
P_{1/L,L^n}*f 都留在一个六阶测试球内。 -/
open MeasureTheory Filter Topology
open scoped ContDiff
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume BMS Dynamics FSp
open Dynamics.Frame
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B R M : ℝ} {A : D.Dynamics P ε} {f t : Test} {ν : Law}
  {F : Dynamics.Frame A g m C B} {U : PairPlan P}

theorem test_probe (A : D.Dynamics P ε) (h : Initial.BoundedTest R M f) (n : ℕ) :
    ∃ t : Test, (∀ x, t x = Initial.probeMean A f n x) ∧
      BoundedTest (R + P.L) (Initial.amplitudeBound D P M) t := by
  let H := Initial.smear D (Initial.dim_lower A) (inv_pos.mpr (zero_lt_one.trans P.L1))
    (Initial.full_slice P n) f
  have he : Initial.probeMean A f n = (H : E3 → ℝ) ∘ euclid.symm :=
    funext (Initial.probe_eq A f n)
  have hc : ContDiff ℝ ∞ (Initial.probeMean A f n) := by
    rw [he]; exact (sm H).comp euclid.symm.contDiff
  let t := (Initial.probe_cpt A h.1 n).toSchwartzMap hc
  have ht : raw t = H := by
    ext x
    exact Initial.probe_eq A f n (euclid x)
  refine ⟨t,fun _ => rfl,closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall,
    Initial.amplitude_nonneg D P h.2.1,fun a ha x => ?_⟩
  · rw [Metric.mem_closedBall,dist_zero_right]
    exact le_of_not_gt fun hn => hx (Initial.probe_support A h.1 n hn.le)
  have hb := h.2.2 a ha
  simp_rw [pa_wd] at hb
  rw [ht,pa_wd]
  have hp := inv_pos.mpr (zero_lt_one.trans P.L1)
  refine (Initial.smear_bound D (Initial.dim_lower A) hp (Initial.full_slice P n)
    (Initial.dim_upper A) _ h.2.1 hb x).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hp (inv_le_one_of_one_le₀ P.L1.le)
      (by linarith [Initial.dim_lower A])) (D.massD_nonneg _)) h.2.1

lemma bounded_line {R' M' a : ℝ} (h : BoundedTest R M f)
    (ht : BoundedTest R' M' t) (ha : |a| ≤ 1) :
    BoundedTest (max R R') (M+M') (f + a • t) := by
  refine ⟨closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall,
    add_nonneg h.2.1 ht.2.1,fun i hi x => ?_⟩
  · by_contra hn
    have hf : x ∉ tsupport f := fun hx => hn (Metric.closedBall_subset_closedBall
      (le_max_left ..) (h.1 hx))
    have ht' : x ∉ tsupport t := fun hx => hn (Metric.closedBall_subset_closedBall
      (le_max_right ..) (ht.1 hx))
    exact hx (by simp [image_eq_zero_of_notMem_tsupport hf,image_eq_zero_of_notMem_tsupport ht'])
  rw [show raw (f + a • t) = raw f + a • raw t from rfl,map_add,map_smul]
  change |(pa i (raw f) : E3 → ℝ) x + a * (pa i (raw t) : E3 → ℝ) x| ≤ _
  refine (abs_add_le ..).trans (add_le_add (h.2.2 i hi x) ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans (ht.2.2 i hi x)

theorem MomentLimit.probe_bound {z : ℕ → ℕ → Law} (d : MomentLimit z ν)
    (A : D.Dynamics P ε) (h : Initial.BoundedTest R M f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n, ∃ t : Test, (∀ x, t x = Initial.probeMean A f n x) ∧
      HasCompactSupport t ∧ |response (z n 1) f t| ≤ K := by
  let M' := Initial.amplitudeBound D P M
  have hf : BoundedTest R M f := h
  obtain ⟨K,hK,hb⟩ := d.bounds (max R (R+P.L)) (M+M')
    (add_nonneg h.2.1 (Initial.amplitude_nonneg _ _ h.2.1))
  obtain ⟨_,_,hb'⟩ := d.bounds R M h.2.1
  refine ⟨K+K,by positivity,fun n => ?_⟩
  obtain ⟨t,ht,hb''⟩ := test_probe A h n
  refine ⟨t,ht,hb''.compact,?_⟩
  have he : Abstract.HasExp (z n 1) := d.limit.1 (n,1)
  exact (paired_bound he h.compact hb''.compact ((hb' f hf).2 n 1).1).trans
    (add_le_add ((hb _ (bounded_line hf hb'' (by norm_num))).2 n 1).2
      ((hb _ (bounded_line hf hb'' (by norm_num))).2 n 1).2)

theorem probe_orbit_bound (ready : ResponseReady D N A g m) (hg : 0 < g)
    (ctx : F.Context U) (d : LimitData A g m ν) (hf : HasCompactSupport f)
    (w : ℕ → A.RealV) (hw : ∀ i, (w i).val.val =
      Initial.propagate A g m 0 0 (wickData A g m 0 Δ₀ 0 .linear) i) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n,
      |∫ x, Initial.probeMean A f n x *
        Frame.atPoint A g m (chooseBox f hf).r f hf w n 1 x| ≤
      K * (Abstract.shell P.L (scalingDimension ε))^n := by
  let b := chooseBox f hf
  obtain ⟨K,hK,h⟩ := d.moments.probe_bound A b.bounded
  refine ⟨K,hK,fun n => ?_⟩
  obtain ⟨t,he,ht,hb⟩ := h n
  rw [field_integral ready hg ctx (d.law n 1) (d.witness n 1) (d.first n 1).1
    (d.first n 1).2 b.bounded b.radius w hw ht,abs_mul] at hb
  have hp := zero_lt_one.trans P.L1
  have hv := Real.rpow_pos_of_pos (pow_pos hp n) (scalingDimension ε)
  rw [abs_of_pos hv,mul_comm] at hb
  simp_rw [he] at hb
  rw [Abstract.shell,Real.rpow_neg hp.le,inv_pow,← div_eq_mul_inv,
    ← Real.rpow_mul_natCast hp.le,mul_comm (scalingDimension ε),Real.rpow_natCast_mul hp.le,
    le_div_iff₀ hv]
  exact hb

end
end ConformalPhi4.Limit
