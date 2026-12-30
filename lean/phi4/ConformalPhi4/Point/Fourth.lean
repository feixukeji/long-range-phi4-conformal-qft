import ConformalPhi4.Point.BandTail

/-! §7 只需对固定深度的括号作四阶差分。直接消去所有二次项，
无需把二次系数从高斯积分中单独提取出来。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Point
noncomputable section
open Flow.FC Flow.FC.DCutoff Dynamics Limit BMS Volume
open Dynamics.Frame
set_option maxHeartbeats 1600000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ C B E : ℝ} {A : D.Dynamics P ε} {z : ℕ → ℕ → Law} {ν : Law}
  {U : PairPlan P} {F : Dynamics.Frame A g μ C B} {m : ℕ}

def fourth (f : ℝ → ℝ) :=
  f 1 + f (-1) - 4 * (f (1/2) + f (-(1/2))) + 6 * f 0

lemma fourth_wick (c g μ a y : ℝ) :
    fourth (fun t => wickDifference c g μ (t*a) y) = (3/2)*g*a^4 := by
  unfold fourth wickDifference wick2 wick4
  ring

def FourthEstimate (A : D.Dynamics P ε) (g μ : ℝ) (z : ℕ → ℕ → Law) (m : ℕ) (E : ℝ) :=
  ∀ n : ℕ, |bracket D P ε z n m 1 - 1 - 4 * (bracket D P ε z n m (1/2) - 1) +
    (3/4) * mainCoefficient A g μ n m| ≤ E*ε^2

theorem fourth_of_first (h : BracketExpansion A g μ z m E) :
    FourthEstimate A g μ z m (5*E) := by
  intro n
  have h₁ := abs_le.mp (h n 1 (by simp))
  have h₂ := abs_le.mp (h n (1/2) (by simp))
  unfold correction at h₁ h₂
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

theorem expansion_of_fourth {K : ℝ} (hk : K*ε ≤ 1/2)
    (h₁ : ∀ n : ℕ, ∀ t ∈ ({1,1/2} : Set ℝ), |bracket D P ε z n m t - 1| ≤ K*ε)
    (h₂ : FourthEstimate A g μ z m E) :
    Expansion A g μ z m (2*K^2+E) := by
  intro n
  let a := mainCoefficient A g μ n m
  let b := bracket D P ε z n m
  let q := b 1 - 1 + a
  refine ⟨freePart D P ε n m + q,fun t ht => ?_⟩
  have hh := abs_le.mp (h₂ n)
  have he : 0 ≤ E * ε^2 := (abs_nonneg _).trans (h₂ n)
  have hb : |b t - 1 - (t^2*q-t^4*a)| ≤ E*ε^2 := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    unfold q a b
    rw [abs_le]
    rcases ht with rfl|rfl <;> constructor <;> linarith only [hh,he]
  have hx : 1/2 ≤ b t := by unfold b; linarith [(abs_le.mp (h₁ n t ht)).1]
  have hp : 0 < b t := by linarith
  have hs : (b t - 1)^2 ≤ (K*ε)^2 := sq_le_sq.mpr ((h₁ n t ht).trans (le_abs_self _))
  have h := (abs_sub_le (Real.log (b t)) (b t-1) (t^2*q-t^4*a)).trans
    (add_le_add (log_error hx) hb)
  rw [log_bracket hp]
  change |t^2 * freePart D P ε n m + Real.log (b t) -
    (t^2 * (freePart D P ε n m + q) - t^4*a)| ≤ _
  rw [show t^2 * freePart D P ε n m + Real.log (b t) -
    (t^2 * (freePart D P ε n m + q) - t^4*a) = Real.log (b t) - (t^2*q-t^4*a) by ring]
  linarith only [h,hs]

theorem fourth_depth (hD : ∃ x, D.g x ≠ 0) (U : PairPlan P) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ E : ℝ, ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ {g μ C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g μ C B}
        {ν : Law} (d : WardCase F U ν),
        FourthEstimate A g μ d.data.vol m E → contrast ν (localTest D) < 0 ∧ NonGaussian ν := by
  obtain ⟨T,K,h⟩ := bracket_bounds D U
  let r := decayRate P
  have hr : 0 ≤ r := (rate_budget U (sourceMass D)).rp.le
  have hr' : r < 1 := (rate_budget U (sourceMass D)).lt
  have ht : Tendsto (fun m : ℕ => 10 * (2 * (T * (1+(m:ℝ)) * r^m))) atTop (𝓝 0) := by
    have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').add
      (tendsto_self_mul_const_pow_of_lt_one hr hr')).const_mul (10*(2*T))
    simp only [add_zero,mul_zero] at ht
    exact ht.congr fun i => by ring
  obtain ⟨m,hm,he⟩ := ((eventually_ge_atTop 1).and
    (ht.eventually_lt_const (quarticFloor_pos hD N))).exists
  refine ⟨m,hm,fun E => ?_⟩
  let b := 2 * (T * (1+(m:ℝ)) * r^m)
  have h₁ : ∀ᶠ ε : ℝ in 𝓝 0, K*ε ≤ 1/2 :=
    (continuous_const.mul continuous_id).continuousAt.eventually_le_const (by simp)
  have h₂ : ∀ᶠ ε : ℝ in 𝓝 0, 10 * ((2*K^2+E)*ε+b) < quarticFloor D N :=
    (show Continuous (fun ε : ℝ => 10 * ((2*K^2+E)*ε+b)) by fun_prop
      ).continuousAt.eventually_lt_const (by simpa [b] using he)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds h₁,
    eventually_nhdsWithin_of_eventually_nhds h₂] with ε hε hε'
  intro g μ C B A F ν d he
  obtain ⟨ht,hs⟩ := h d
  have hn := negative_contrast d.data.moments F.critical hm
    (expansion_of_fourth hε (fun n => hs n m hm) he) (tail_of_bracket hε hs ht hm) hε'
  exact ⟨hn,nonGaussian_of_contrast d.even hn⟩

end
end ConformalPhi4.Point
