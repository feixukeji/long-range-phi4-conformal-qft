/-
含参数的积分沿二维仿射子空间的光滑性：由沿直线的射流的界推出。
-/
import ConformalPhi4.Model

open Finset MeasureTheory ProbabilityTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling Step JetK

namespace Fld

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] {L : ℕ} {F : Fld 𝔽 L}

/-- 方形上的四个角。 -/
noncomputable def cor (q₀ : ℝ × ℝ) (b : Bool × Bool) : ℝ × ℝ :=
  (q₀.1 + (if b.1 then 1 else -1), q₀.2 + (if b.2 then 1 else -1))

/-- 凸的指数在方形上不超过四个角上的值之和。 -/
lemma E_sq (X : Finset Blk) (ζ φ : 𝔽) (T : ℝ × ℝ →ₗ[ℝ] 𝔽) {q₀ q : ℝ × ℝ} (hq : q ∈ Metric.ball q₀ 1) :
    Real.exp (F.E X ζ (φ + T q)) ≤ ∑ b : Bool × Bool, Real.exp (F.E X ζ (φ + T (cor q₀ b))) := by
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hq
  have hT : ∀ r : ℝ × ℝ, T r = r.1 • T (1, 0) + r.2 • T (0, 1) := fun r => by
    rw [← map_smul, ← map_smul, ← map_add]; congr 1; ext <;> simp
  have h1 := E_line (F := F) X ζ (φ + q.2 • T (0, 1)) (T (1, 0)) hq.1
  have h2 := E_line (F := F) X ζ (φ + (q₀.1 - 1) • T (1, 0)) (T (0, 1)) hq.2
  have h3 := E_line (F := F) X ζ (φ + (q₀.1 + 1) • T (1, 0)) (T (0, 1)) hq.2
  have e1 : ∀ a b : ℝ, φ + b • T (0, 1) + a • T (1, 0) = φ + T (a, b) := fun a b => by
    rw [hT (a, b)]; simp only; abel
  have e2 : ∀ a b : ℝ, φ + a • T (1, 0) + b • T (0, 1) = φ + T (a, b) := fun a b => by
    rw [hT (a, b)]; simp only; abel
  rw [e1, e1, e1] at h1
  rw [e2, e2, e2] at h2 h3
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, cor, if_true, Bool.false_eq_true, if_false, ← sub_eq_add_neg]
  have h4 : φ + T q = φ + T (q.1, q.2) := rfl
  rw [h4]; linarith

/-- **含参数的积分沿二维仿射子空间光滑。** -/
theorem sm_int {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (X : Finset Blk) {a : Ω → 𝔽 → ℝ}
    (hn : ∀ ω φ (T : ℝ × ℝ →ₗ[ℝ] 𝔽), ContDiff ℝ nj fun q : ℝ × ℝ => ((a ω (φ + T q) : ℝ) : ℂ))
    (hm : ∀ φ, Measurable fun ω => a ω φ) {M : Ω → 𝔽 → ℝ}
    (hJ : ∀ ω φ f, (∀ x ∈ X, F.p x f ≤ 1) → J (fun s : ℝ => ((a ω (φ + s • f) : ℝ) : ℂ)) 0 ≤ M ω φ)
    (hM : ∀ φ (T : ℝ × ℝ →ₗ[ℝ] 𝔽) q₀, ∃ b : Ω → ℝ, Integrable b μ ∧ ∀ ω, ∀ q ∈ Metric.ball q₀ 1,
      M ω (φ + T q) ≤ b ω) (φ : 𝔽) (T : ℝ × ℝ →ₗ[ℝ] 𝔽) :
    ContDiff ℝ nj fun q : ℝ × ℝ => ((∫ ω, a ω (φ + T q) ∂μ : ℝ) : ℂ) := by
  -- 小的 `T`
  have key : ∀ T : ℝ × ℝ →ₗ[ℝ] 𝔽, (∀ x ∈ X, ∀ v, F.p x (T v) ≤ ‖v‖) →
      ContDiff ℝ nj fun q : ℝ × ℝ => ((∫ ω, a ω (φ + T q) ∂μ : ℝ) : ℂ) := by
    intro T hT
    have h1 : (fun q : ℝ × ℝ => ((∫ ω, a ω (φ + T q) ∂μ : ℝ) : ℂ)) =
        fun q => ∫ ω, ((a ω (φ + T q) : ℝ) : ℂ) ∂μ := funext fun q => integral_ofReal.symm
    rw [h1]
    refine Polar.contDiff_integral nj (fun q => (hm _).complex_ofReal.aestronglyMeasurable)
      (fun ω => hn ω φ T) fun q₀ => ?_
    obtain ⟨b, hbi, hb⟩ := hM φ T q₀
    refine ⟨fun ω => (nj : ℝ) ^ nj * b ω, hbi.const_mul _, fun ω q hq m hm' => ?_⟩
    have h2 := Polar.iter_le hm' (hn ω φ T) (p := q) (B := b ω) fun v hv => ?_
    · refine h2.trans (mul_le_mul_of_nonneg_right ?_ ?_)
      · rcases Nat.eq_zero_or_pos m with rfl | hm0
        · norm_num [nj]
        · calc (m : ℝ) ^ m ≤ (nj : ℝ) ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hm') _
            _ ≤ (nj : ℝ) ^ nj := pow_le_pow_right₀ (by norm_num [nj]) hm'
      · exact (J_nonneg _ _).trans ((hJ ω (φ + T q) 0 fun x _ => by rw [map_zero]; exact zero_le_one).trans (hb ω q hq))
    · have h3 := (hJ ω (φ + T q) (T v) fun x hx => (hT x hx v).trans hv).trans (hb ω q hq)
      refine le_trans (le_of_eq ?_) h3
      unfold J
      congr 1
      funext s
      rw [map_add, map_smul, add_assoc]
  set c : ℝ := 1 + ∑ x ∈ X, (F.p x (T (1, 0)) + F.p x (T (0, 1))) with hc
  have hc0 : 0 < c := by
    have : 0 ≤ ∑ x ∈ X, (F.p x (T (1, 0)) + F.p x (T (0, 1))) :=
      sum_nonneg fun x _ => add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
    linarith
  have h4 := key (c⁻¹ • T) fun x hx v => ?_
  · have h5 : (fun q : ℝ × ℝ => ((∫ ω, a ω (φ + T q) ∂μ : ℝ) : ℂ)) =
        (fun q : ℝ × ℝ => ((∫ ω, a ω (φ + (c⁻¹ • T) q) ∂μ : ℝ) : ℂ)) ∘ fun q => c • q := by
      funext q
      simp only [Function.comp, LinearMap.smul_apply, map_smul]
      rw [smul_smul, mul_inv_cancel₀ hc0.ne', one_smul]
    rw [h5]
    exact h4.comp (contDiff_const_smul c)
  · have h6 : T v = v.1 • T (1, 0) + v.2 • T (0, 1) := by
      rw [← map_smul, ← map_smul, ← map_add]; congr 1; ext <;> simp
    rw [LinearMap.smul_apply, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc0),
      inv_mul_le_iff₀ hc0, h6]
    refine (map_add_le_add _ _ _).trans ?_
    rw [map_smul_eq_mul, map_smul_eq_mul]
    have h7 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
    have h8 : ‖v.2‖ ≤ ‖v‖ := norm_snd_le v
    have h9 := single_le_sum (f := fun x => F.p x (T (1, 0)) + F.p x (T (0, 1)))
      (fun x _ => add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)) hx
    have h10 : 0 ≤ F.p x (T (1, 0)) := apply_nonneg _ _
    have h11 : 0 ≤ F.p x (T (0, 1)) := apply_nonneg _ _
    calc _ ≤ ‖v‖ * F.p x (T (1, 0)) + ‖v‖ * F.p x (T (0, 1)) :=
          add_le_add (mul_le_mul_of_nonneg_right h7 h10) (mul_le_mul_of_nonneg_right h8 h11)
      _ = ‖v‖ * (F.p x (T (1, 0)) + F.p x (T (0, 1))) := by ring
      _ ≤ ‖v‖ * c := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ = c * ‖v‖ := mul_comm _ _

end Fld

end Flow

end ConformalPhi4
