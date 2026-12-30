import ConformalPhi4.Point.EvenLaw
import ConformalPhi4.Point.Quartic
import ConformalPhi4.Limit.UniformResponse

/-! §7 末尾的四次差分与选参。只需对 t=1,1/2 做一阶展开。
本文件的排除高斯结论使用 Mathlib 的 HasGaussianLaw。 -/
open MeasureTheory ProbabilityTheory Filter Topology
namespace ConformalPhi4.Point
noncomputable section
open Flow.FC Flow.FC.DCutoff Dynamics Limit BMS
open Abstract (lap)
set_option maxHeartbeats 900000
variable {ν : Law} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ : ℝ} {A : D.Dynamics P ε} {z : ℕ → ℕ → Law}

def contrast (v : Law) (f : Test) :=
  Real.log (lap v f) - 4 * Real.log (lap v ((1/2:ℝ) • f))

theorem gaussian_contrast (he : Invariant ν flipTest) (f : Test)
    (h : HasGaussianLaw (fun φ => φ f) ν) : contrast ν f = 0 := by
  let X := fun φ : Field R3 => φ f
  have hz : ∫ φ, X φ ∂ν = 0 := by
    simpa [X] using (odd_zero he odd_one (fun _ => f))
  have ht (t : ℝ) : Real.log (lap ν (t • f)) = Var[X;ν].toNNReal * t^2 / 2 := by
    have h' : ν.map X = gaussianReal (∫ φ, X φ ∂ν) Var[X;ν].toNNReal := h.map_eq_gaussianReal
    rw [hz] at h'
    have hl : lap ν (t • f) = mgf X ν t := by simp [X,Abstract.lap,mgf]
    rw [hl,mgf_gaussianReal h',zero_mul,zero_add,Real.log_exp]
  have h₁ := ht 1
  rw [one_smul] at h₁
  rw [contrast,h₁,ht]
  ring

/-- 反号不变性使高斯边缘的均值为零。退化高斯也被差分排除。 -/
theorem nonGaussian_of_contrast (he : Invariant ν flipTest) {f : Test}
    (hc : contrast ν f < 0) : NonGaussian ν := by
  refine ⟨f, fun m v h => hc.ne (gaussian_contrast he f ?_)⟩
  constructor
  rw [h]
  infer_instance

/-- 固定红外深度 m 的一阶余项界，允许合并所有二次项。 -/
def Expansion (A : D.Dynamics P ε) (g μ : ℝ) (z : ℕ → ℕ → Law) (m : ℕ) (E : ℝ) :=
  ∀ n : ℕ, ∃ Q : ℝ, ∀ t ∈ ({1,1/2} : Set ℝ),
    |Real.log (lap (z n m) (t • localTest D)) -
      (t^2 * Q - t^4 * mainCoefficient A g μ n m)| ≤ E * ε^2

/-- 允许红外尾带有任意纯二次项，特别是自由协方差的差。 -/
def Tail (D : DCutoff) (ε : ℝ) (z : ℕ → ℕ → Law) (m : ℕ) (E : ℝ) :=
  ∀ n k : ℕ, m ≤ k → ∃ Q : ℝ, ∀ t ∈ ({1,1/2} : Set ℝ),
    |Real.log (lap (z n k) (t • localTest D)) -
      Real.log (lap (z n m) (t • localTest D)) - t^2 * Q| ≤ E * ε

theorem negative_contrast (h : MomentLimit z ν) (H : A.Critical g μ)
    {m : ℕ} (hm : 1 ≤ m) {E T : ℝ} (e : Expansion A g μ z m E)
    (tail : Tail D ε z m T) (small : 10 * (E*ε + T) < quarticFloor D N) :
    contrast ν (localTest D) < 0 := by
  have := h.prob
  have hε := A.S.small.range.1
  have ht (f : Test) (hf : HasCompactSupport f) :
      Tendsto (fun i : ℕ × ℕ => Real.log (lap (z i.1 i.2) f)) atTop
        (𝓝 (Real.log (lap ν f))) :=
    (h.limit.2 f hf).log (integral_exp_pos (h.exp _ hf)).ne'
  let f := localTest D
  have hf := localTest_cpt D
  have hf' : HasCompactSupport ((1/2:ℝ) • f : Test) :=
    HasCompactSupport.smul_left (f := fun _ => (1/2:ℝ)) hf
  have ht' : Tendsto (fun i : ℕ × ℕ => contrast (z i.1 i.2) f) atTop
      (𝓝 (contrast ν f)) := (ht f hf).sub ((ht _ hf').const_mul 4)
  have hle : contrast ν f ≤ -(3/4) * (quarticFloor D N * ε) + 5*(E*ε^2 + T*ε) := by
    refine le_of_tendsto ht' ?_
    filter_upwards [eventually_ge_atTop (0,m)] with i hi
    obtain ⟨Q,hQ⟩ := e i.1
    obtain ⟨R,hR⟩ := tail i.1 i.2 hi.2
    have h₁ := (abs_le.mp (hQ 1 (by simp))).2
    have h₂ := (abs_le.mp (hQ (1/2) (by simp))).1
    have h₃ := (abs_le.mp (hR 1 (by simp))).2
    have h₄ := (abs_le.mp (hR (1/2) (by simp))).1
    rw [one_smul] at h₁ h₃
    unfold contrast f
    linarith only [h₁,h₂,h₃,h₄,H.quartic_lower hm i.1]
  have h₀ : 0 ≤ E * ε^2 := by
    obtain ⟨_,he⟩ := e 0
    exact (abs_nonneg _).trans (he 1 (by simp))
  have h₁ : 0 ≤ T * ε := by
    obtain ⟨_,he⟩ := tail 0 m le_rfl
    exact (abs_nonneg _).trans (he 1 (by simp))
  exact hle.trans_lt (by linarith only [mul_lt_mul_of_pos_right small hε,h₀,h₁])

end
end ConformalPhi4.Point
