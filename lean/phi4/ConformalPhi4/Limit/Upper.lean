import ConformalPhi4.Limit.Convergence

/-! 命题 6.1 的紫外端。先在裸空间合并源项和交叉项，再作两次变量代换。
V 的输入为裸坐标，σ 的输入为物理坐标。 -/
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume
variable {Λ : ℝ} (hΛ : 0 < Λ)

def coeff (α : ℝ) (b x : R3) := α + 2 * ⟪b,x⟫
def barePoint (Λ : ℝ) (x : R3) : E3 := Λ • WithLp.ofLp x
def physPoint (Λ : ℝ) (x : E3) : R3 := Λ⁻¹ • euclid x

include hΛ in
lemma phys_bare (x : R3) : physPoint Λ (barePoint Λ x) = x := by
  rw [physPoint,barePoint,map_smul,inv_smul_smul₀ hΛ.ne']; rfl

lemma coeff_bare (Λ α : ℝ) (b : R3) (x : E3) :
    coeff α b (physPoint Λ x) = coeff α (Λ⁻¹ • b) (euclid x) := by
  rw [coeff,coeff,physPoint,real_inner_smul_left,real_inner_smul_right]

include hΛ in
lemma bare_source_point (Δ : ℝ) (f : Test) (x : R3) :
    bareSource Λ Δ f (barePoint Λ x) = Λ^(Δ-3) * f x := by
  rw [bareSource,nextSource,Function.comp_apply,barePoint,inv_smul_smul₀ hΛ.ne',
    Real.inv_rpow hΛ.le,← Real.rpow_neg hΛ.le,neg_sub]; rfl

include hΛ in
lemma bare_integral (F : E3 → ℝ) :
    ∫ x, F x = Λ^3 * ∫ x : R3, F (barePoint Λ x) := by
  rw [show (∫ x : R3, F (barePoint Λ x)) = ∫ x : E3, F (Λ • x) from
    int_R3 (fun y => F (Λ • y)),Measure.integral_comp_smul volume F Λ,
    show Module.finrank ℝ E3 = 3 by simp,abs_of_pos (by positivity),smul_eq_mul,
    mul_inv_cancel_left₀ (by positivity)]

def upperKernel (D : DCutoff) (Λ : ℝ) (σ : R3 → ℝ) (x y : E3) :=
  (σ (physPoint Λ x) + σ (physPoint Λ y))/2 * D.u (euclid (x-y))

def bareUpper (D : DCutoff) (Δ Λ : ℝ) (σ : R3 → ℝ) (f : Test) (V : E3 → ℝ) :=
  ∫ x, ∫ y, upperKernel D Λ σ x y * bareSource Λ Δ f x *
    ((1/2:ℝ) * bareSource Λ Δ f y - V y)

lemma kernel_integrable (D : DCutoff) : Integrable D.u :=
  D.u_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall 0 1) fun x hx => D.u_support x
      (by rw [Metric.mem_closedBall,dist_zero_right,not_le] at hx; exact hx.le))

include hΛ in
lemma upper_kernel_point (D : DCutoff) (σ : R3 → ℝ) (x y : R3) :
    upperKernel D Λ σ (barePoint Λ x) (barePoint Λ y) =
      (σ x + σ y)/2 * D.u (Λ • (x-y)) := by
  rw [upperKernel,phys_bare hΛ,phys_bare hΛ,map_sub,barePoint,barePoint,map_smul,map_smul,
    ← smul_sub]; rfl

include hΛ in
theorem upper_scale (D : DCutoff) (Δ : ℝ) (σ : R3 → ℝ) (f : Test) (V : E3 → ℝ) :
    bareUpper D Δ Λ σ f V = ∫ x, ∫ y, (σ x + σ y)/2 * D.u (Λ • (x-y)) * f x *
      ((1/2:ℝ) * Λ^(2*Δ) * f y - Λ^(Δ+3) * V (barePoint Λ y)) := by
  rw [bareUpper,bare_integral hΛ,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [bare_integral hΛ,← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  have he : Λ^3 * Λ^(Δ-3) = Λ^Δ := by
    rw [← Real.rpow_natCast,← Real.rpow_add hΛ]; push_cast; ring_nf
  have ht : Λ^(2*Δ) = Λ^Δ * Λ^Δ := by rw [two_mul,Real.rpow_add hΛ]
  have hu : Λ^(Δ+3) = Λ^Δ * Λ^3 := by rw [Real.rpow_add hΛ,Real.rpow_ofNat]
  rw [upper_kernel_point hΛ,bare_source_point hΛ,bare_source_point hΛ,ht,hu,← he]
  ring

include hΛ in
lemma defect_scale (σ : R3 → ℝ) (O : E3 → ℝ) :
    (∫ x, σ (physPoint Λ x) * O x) = ∫ x, σ x * (Λ^3 * O (barePoint Λ x)) := by
  rw [bare_integral hΛ,← integral_const_mul]
  simp only [phys_bare hΛ,mul_left_comm (Λ^3)]

lemma coeff_dil : coeff 1 0 = fun _ => 1 := by ext; simp [coeff]
lemma coeff_special (b : R3) : coeff 0 b = fun x => 2 * ⟪b,x⟫ := by ext; simp [coeff]

end
end ConformalPhi4.Limit
