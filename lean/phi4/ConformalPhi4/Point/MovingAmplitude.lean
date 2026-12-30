import ConformalPhi4.Point.MovingOrigin

/-! §7 amplitude 第一式，对任意裸点和任意合法锚块。
探针只读取当前一步之前的高斯带。 -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling Volume Classical BMS Dynamics FSp
open Dynamics.Frame
set_option maxHeartbeats 2400000
set_option maxRecDepth 6200
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B M : ℝ} {A : D.Dynamics P ε} {n : ℕ}
  {F : Dynamics.Frame A g m C B} {U : PairPlan P} {ν : Law}
  {y : Blk} {z : E3}

def calibrationCost (D : DCutoff) (P : Plan N) (M : ℝ) :=
  probeNorm D P 1 M 3 * attachRate P * (readPrice P .linear + D.massD [] * M)

def TrialRoom (D : DCutoff) (P : Plan N) (ε : ℝ) :=
  ∃ M : ℝ, Initial.BoundedTest 1 M (Initial.shellTest D) ∧
    calibrationCost D P M * ε^(1/2:ℝ) ≤ Initial.shortMean D / 2 ∧
    probeNorm D P 1 M 3 * ε^(1/3:ℝ) ≤ Initial.shortMean D / 2

theorem trial_room (hd : ∃ x, D.g x ≠ 0) (P : Plan N) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, TrialRoom D P ε := by
  obtain ⟨M,hM⟩ := Initial.shell_ball D
  have hp := half_pos (Initial.short_pos hd)
  filter_upwards [eventually_power_le (calibrationCost D P M) hp (by norm_num : (0:ℝ) < 1/2),
    eventually_power_le (probeNorm D P 1 M 3) hp (by norm_num : (0:ℝ) < 1/3)] with ε ht hu
  exact ⟨M,hM,by simpa using ht,by simpa using hu⟩

variable (d : PointCase F U ν) (hf : Initial.BoundedTest 1 M (Initial.shellTest D))
   (h₁ : calibrationCost D P M * ε^(1/2:ℝ) ≤ Initial.shortMean D / 2)
   (h₂ : probeNorm D P 1 M 3 * ε^(1/3:ℝ) ≤ Initial.shortMean D / 2)

include d hf h₁ h₂ in
lemma trial_lower (s : LinearSite A g m n y z) (hn : 1 ≤ n) :
    probeNorm D P 1 M 3 * ε^(1/3:ℝ) ≤
      |localTrial A g m n (Initial.shellTest D) hf.compact z s.mark.val| := by
  have h := local_lead d.toWardCase (trial_at hf z) (by norm_num)
    (trial_mem s) (trial_den d.toWardCase hf n z) s
  dsimp only at h
  rw [Initial.offset_center] at h
  have hs := Initial.offset_size A n hf 0
  have hp := probeNorm_pos D P 1 hf.2.1 3
  have ha := attachRate_pos P
  have he := A.S.small.range.1
  have hi := h.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hs) (mul_nonneg hp.le ha.le))
    (by positivity : 0 ≤ ε^(1/2:ℝ))).trans h₁)
  unfold localTrial
  refine le_trans h₂ (le_trans ?_ (le_abs_self _))
  linarith only [Initial.short_lower A hn,(abs_le.mp hi).1]

private lemma identify_scale {x v w a q r b θ : ℝ} (hv : x = a*v+w)
    (hq : 0 < q) (hs : q*θ ≤ |v|) (hw : |w| ≤ q*r) (hx : |x| ≤ b) :
    θ * |a| ≤ r + b / q := by
  have h₀ := abs_sub x w
  rw [hv,add_sub_cancel_right,abs_mul] at h₀
  rw [hv] at hx
  apply le_of_mul_le_mul_left _ hq
  rw [mul_add,mul_div_cancel₀ _ hq.ne']
  linarith only [h₀,hx,hw,mul_le_mul_of_nonneg_right hs (abs_nonneg a)]

include d hf h₁ h₂ in
lemma trial_control :
    ∃ K ≥ (0:ℝ), ∀ {y z} (u : MovingPath F y z) (i : ℕ),
      ε^(1/3:ℝ) * |u.amp i| ≤ u.cost i + K*(Wick.rate P.L ε .linear)^i := by
  let q := probeNorm D P 1 M 3
  have hq : 0 < q := probeNorm_pos D P 1 hf.2.1 3
  obtain ⟨J,hJ,h⟩ := d.trial_uniform hf
  refine ⟨max 1 (J/q),le_trans zero_le_one (le_max_left ..),?_⟩
  intro y z u i
  by_cases hi : i = 0
  · rw [hi,u.zero.1,u.zero.2,abs_one,mul_one,pow_zero,mul_one,zero_add]
    exact d.gap.1.small.trans (le_max_left ..)
  have he := local_affine d.toWardCase (trial_at hf (location P z i)) (by norm_num)
    (trial_mem (u.site i)) i (u.site i).mark (u.v i).rest (u.amp i)
  have hh := identify_scale he hq (trial_lower d hf h₁ h₂ (u.site i) (by omega))
    (trial_bound d.toWardCase hf (u.site i) (u.v i).rest) (h u i)
  refine hh.trans (add_le_add le_rfl ?_)
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg d.gap.1.pos.le _)

def AllAmplitudes (F : Dynamics.Frame A g m C B) :=
  ∃ K ≥ (0:ℝ), ∀ {y : Blk} {z : E3}, y.lev = 0 → z ∈ cube y.pos →
    ∃ u : MovingPath F y z, ∀ i : ℕ,
      Anchored.size (u.v i).value ≤ K * ((P.L:ℝ)^(-scalingDimension ε))^i ∧
      ∑ X ∈ Flow.sm P.L (Initial.anchorAt P.L y i), |(u.v i).coeff X| ≤
        K * ((P.L:ℝ)^(-scalingDimension ε))^(i+1)

include d in
theorem PointCase.moving_amplitude (h : TrialRoom D P ε) : AllAmplitudes F := by
  obtain ⟨M,hf,h₁,h₂⟩ := h
  obtain ⟨K,hK,h⟩ := trial_control d hf h₁ h₂
  let t := (3*K)/ε^(1/3:ℝ)
  let J := (t * readPrice P .linear + 2*K) / ε^2
  refine ⟨max J K,hK.trans (le_max_right ..),?_⟩
  intro y z hy hz
  obtain ⟨u⟩ := moving_path d.ctx d.wide hy hz
  refine ⟨u,fun i => ?_⟩
  obtain ⟨ha,hb⟩ := u.amplitude_bound d.gap hK (h u) i
  rw [(rates P ε).1] at ha hb
  have hp := (zero_lt_one.trans P.L1)
  exact ⟨ha.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by unfold Abstract.shell; positivity)),
    hb.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by unfold Abstract.shell; positivity))⟩

end
end ConformalPhi4.Limit
