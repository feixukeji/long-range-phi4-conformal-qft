import ConformalPhi4.Point.FirstOrder
import ConformalPhi4.Point.Interval

/-! 从未取对数的两个余项界推出 §7 的严格四次差分。
固定 m 后才选 ε 的阈值，允许一阶展开的常数依赖于 m。 -/
open MeasureTheory ProbabilityTheory Filter Topology
namespace ConformalPhi4.Point
noncomputable section
open Flow.FC Flow.FC.DCutoff Dynamics Limit BMS Volume
set_option maxHeartbeats 1200000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ C B : ℝ} {A : D.Dynamics P ε} {z : ℕ → ℕ → Law} {ν : Law}
  {U : PairPlan P} {F : Dynamics.Frame A g μ C B}

lemma log_half {x y : ℝ} (hx : 1/2 ≤ x) (hy : 1/2 ≤ y) :
    |Real.log x - Real.log y| ≤ 2 * |x-y| := by
  have aux (a b : ℝ) (ha : 1/2 ≤ a) (hb : 1/2 ≤ b) :
      Real.log a - Real.log b ≤ 2 * |a-b| := by
    have hp : 0 < a := by linarith
    have hp' : 0 < b := by linarith
    rw [← Real.log_div hp.ne' hp'.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hp hp')).trans ?_
    rw [div_sub_one hp'.ne',div_le_iff₀ hp']
    nlinarith only [le_abs_self (a-b),mul_le_mul_of_nonneg_right hb (abs_nonneg (a-b))]
  rw [abs_sub_le_iff]
  exact ⟨aux _ _ hx hy,by rw [abs_sub_comm]; exact aux _ _ hy hx⟩

/-- §4 epsilontail 的两深度版本，只用于两个源。 -/
def BracketTail (D : DCutoff) (P : Plan N) (ε : ℝ) (z : ℕ → ℕ → Law) (T r : ℝ) :=
  ∀ n m k : ℕ, 1 ≤ m → m ≤ k → ∀ t ∈ ({1,1/2} : Set ℝ),
    |bracket D P ε z n k t - bracket D P ε z n m t| ≤ T * (1+m) * r^m * ε

def BracketSmall (D : DCutoff) (P : Plan N) (ε : ℝ) (z : ℕ → ℕ → Law) (K : ℝ) :=
  ∀ n m : ℕ, 1 ≤ m → ∀ t ∈ ({1,1/2} : Set ℝ), |bracket D P ε z n m t - 1| ≤ K*ε

def BracketExpansion (A : D.Dynamics P ε) (g μ : ℝ) (z : ℕ → ℕ → Law)
    (m : ℕ) (E : ℝ) :=
  ∀ n : ℕ, ∀ t ∈ ({1,1/2} : Set ℝ),
    |bracket D P ε z n m t - 1 - correction A g μ n m t| ≤ E*ε^2

lemma tail_of_bracket {T r K : ℝ} {m : ℕ} (hk : K * ε ≤ 1/2)
    (hs : BracketSmall D P ε z K) (ht : BracketTail D P ε z T r) (hm : 1 ≤ m) :
    Tail D ε z m (2 * (T * (1+m) * r^m)) := by
  refine fun n k h => ⟨freePart D P ε n k - freePart D P ε n m,fun t ht' => ?_⟩
  have hlo (i) (hi : 1 ≤ i) : 1/2 ≤ bracket D P ε z n i t := by
    linarith [(abs_le.mp (hs n i hi t ht')).1]
  have pos (i) (hi : 1 ≤ i) : 0 < bracket D P ε z n i t := by linarith [hlo i hi]
  rw [log_bracket (pos k (hm.trans h)),log_bracket (pos m hm)]
  have he := (log_half (hlo k (hm.trans h)) (hlo m hm)).trans
    (mul_le_mul_of_nonneg_left (ht n m k hm h t ht') zero_le_two)
  rw [← mul_assoc] at he
  convert! he using 2
  ring

theorem choose_depth (hD : ∃ x, D.g x ≠ 0) (P : Plan N) (T K : ℝ)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ E : ℝ, ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ {g μ C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g μ C B}
        {U : PairPlan P} {ν : Law} (d : PointCase F U ν),
        BracketSmall D P ε d.data.vol K → BracketTail D P ε d.data.vol T r →
        BracketExpansion A g μ d.data.vol m E →
        contrast ν (localTest D) < 0 ∧
          NonGaussian ν := by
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
  intro g μ C B A F U ν d hs ht he
  have hn := negative_contrast d.data.moments F.critical hm
    (expansion_of_bracket hε (fun n => hs n m hm) he) (tail_of_bracket hε hs ht hm) hε'
  exact ⟨hn,nonGaussian_of_contrast d.even hn⟩

end
end ConformalPhi4.Point
