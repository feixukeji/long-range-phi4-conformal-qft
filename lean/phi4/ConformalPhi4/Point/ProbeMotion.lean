import ConformalPhi4.Point.ProbeBound

/-! 平移探针的差商。将平移移到固定的紧支检验函数上，只花一阶导数。
归一化后全族位于同一个六阶球内。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume BMS Dynamics FSp
open Smear (tr)
set_option maxHeartbeats 1100000
set_option maxRecDepth 5000

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε R M : ℝ} {A : D.Dynamics P ε} {f : Test} {ν : Law}

def trDiff (a b : R3) (f : Test) := ‖a-b‖⁻¹ • (tr a f - tr b f)

lemma trDiff_exact (a b : R3) (f : Test) : ‖a-b‖ • trDiff a b f = tr a f - tr b f := by
  by_cases h : a = b
  · subst a; simp [trDiff]
  exact smul_inv_smul₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)) _

lemma trDiff_seminorm (f : Test) {d : ℝ} (hd : 0 ≤ d) {a b : R3}
    (ha : ‖a‖ ≤ d) (hb : ‖b‖ ≤ d) :
    SchwartzSep.P R3 16 (trDiff a b f) ≤
      (1+d)^16 * (2^16 * ((1+2*d)^16 * (2^17 * SchwartzSep.P R3 17 f))) := by
  have he : tr a f - tr b f = tr b (tr (a-b) f - f) := by
    ext x; simp [Smear.tr_apply,show x-b-(a-b) = x-a by abel]
  have hp := apply_nonneg (SchwartzSep.P R3 17) f
  by_cases h : a = b
  · subst a; simp only [trDiff,sub_self,smul_zero,map_zero]; positivity
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hu : ‖a-b‖ ≤ 2*d := (norm_sub_le a b).trans (by linarith)
  rw [trDiff,map_smul_eq_mul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),
    inv_mul_le_iff₀ hn,he]
  refine (Smear.tr_bd 16 b _).trans ?_
  have h₁ := Smear.tr_lip 16 (a-b) f
  rw [mul_comm ‖a-b‖,mul_assoc,mul_assoc]
  gcongr
  exact h₁.trans (by gcongr)

lemma trDiff_bounded (hf : HasCompactSupport f) {d : ℝ} (hd : 0 ≤ d) :
    ∃ R M : ℝ, 0 ≤ M ∧ ∀ a b : R3, ‖a‖ ≤ d → ‖b‖ ≤ d →
      Initial.BoundedTest R M (trDiff a b f) := by
  obtain ⟨R,hR⟩ := hf.isBounded.subset_closedBall 0
  let M := (1+d)^16 * (2^16 * ((1+2*d)^16 * (2^17 * SchwartzSep.P R3 17 f)))
  have hM : 0 ≤ M := by
    have := apply_nonneg (SchwartzSep.P R3 17) f
    unfold M; positivity
  refine ⟨R+d,2^16 * M,by positivity,fun a b ha hb =>
    ⟨closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall,by positivity,?_⟩⟩
  · rw [Metric.mem_closedBall,dist_zero_right]
    by_contra! h
    have hz (z : R3) (hz : ‖z‖ ≤ d) : tr z f x = 0 := by
      refine image_eq_zero_of_notMem_tsupport (f := f) (x := x-z) fun hh => ?_
      have hy := Metric.mem_closedBall.mp (hR hh)
      rw [dist_zero_right] at hy
      linarith [norm_sub_norm_le x z]
    exact hx (by simp [trDiff,hz a ha,hz b hb])
  intro i hi x
  rw [pa_wd]
  have hl : (wd i).length ≤ 16 := by
    have := (mem_mi.mp hi)
    simp only [wd,List.length_append,List.length_replicate]; omega
  have hw : wt4 x ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (le_add_of_nonneg_right (norm_nonneg _)) (by norm_num)
  have hp := apply_nonneg (SchwartzSep.P R3 16) (trDiff a b f)
  exact (raw_weighted (trDiff a b f) _ hl x).trans
    ((mul_le_of_le_one_right (by positivity) hw).trans
      (mul_le_mul_of_nonneg_left (trDiff_seminorm f hd ha hb) (by positivity)))

theorem probe_motion (A : D.Dynamics P ε) (f : Test) (n : ℕ) (a b x : R3) :
    Initial.probeMean A f n (x-a) - Initial.probeMean A f n (x-b) =
      ‖a-b‖ * Initial.probeMean A (trDiff a b f) n x := by
  have he (s : R3) : Initial.probeMean A f n (x-s) = Initial.probeMean A (tr s f) n x := by
    unfold Initial.probeMean
    conv_rhs => rw [← integral_add_right_eq_self _ s]
    exact integral_congr_ae (ae_of_all _ fun y => by
      simp only [Smear.tr_apply,add_sub_cancel_right,show x-(y+s) = x-s-y by abel])
  rw [he,he,← Initial.probe_smul,trDiff_exact]
  have hd := Cov141.PU_cont (dim_lower A) D.u_cont ((P.L:ℝ)⁻¹) ((P.L:ℝ)^n)
  have hi (s) : Integrable (fun y => D.P (scalingDimension ε) (P.L:ℝ)⁻¹
      ((P.L:ℝ)^n) (x-y) * tr s f y) := by
    have hg : HasCompactSupport (fun y => D.P (scalingDimension ε) (P.L:ℝ)⁻¹
        ((P.L:ℝ)^n) (x-y)) := by
      refine HasCompactSupport.intro (isCompact_closedBall x (P.L:ℝ)) fun y hy => ?_
      rw [Metric.mem_closedBall,dist_comm,dist_eq_norm,not_le] at hy
      have hp := zero_lt_one.trans P.L1
      exact Initial.slice_zero D (inv_pos.mpr hp) (Initial.full_slice P n) _
        (by rw [← div_eq_inv_mul,le_div_iff₀ hp,one_mul]; exact hy.le)
    exact ((hd.comp (continuous_const.sub continuous_id)).mul (tr s f).continuous
      ).integrable_of_hasCompactSupport hg.mul_right
  rw [Initial.probeMean,Initial.probeMean,Initial.probeMean,← integral_sub (hi a) (hi b)]
  exact integral_congr_ae (ae_of_all _ fun _ => (mul_sub ..).symm)

end
end ConformalPhi4.Limit
