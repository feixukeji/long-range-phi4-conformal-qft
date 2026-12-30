/-
乘积空间上部分积分的 Cameron–Martin 公式。
-/
import ConformalPhi4.NoiseLin
import ConformalPhi4.RevealSum

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Reveal

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- 在 `A` 的胞腔上平移噪声。 -/
def sh (v : C → LS) (A : Finset C) (σ : C → Yc) : C → Yc := fun c => if c ∈ A then ((σ c).1 + (v c).c, (σ c).2) else σ c

/-- 指数。 -/
noncomputable def lw (v : C → LS) (A : Finset C) (σ : C → Yc) : ℝ := ∑ c ∈ A, ((v c).lin (σ c).1 - ‖v c‖ ^ 2 / 2)

lemma lw_meas (v : C → LS) (A : Finset C) : Measurable (lw v A) :=
  Finset.measurable_sum _ fun c _ => ((v c).lin_meas.comp (measurable_pi_apply c).fst).sub_const _

/-- 单个胞腔。 -/
lemma cm_one (g : LS) {F : Yc → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F (y.1 + g.c, y.2) ∂γY = ∫⁻ y, ENNReal.ofReal (Real.exp (g.lin y.1 - ‖g‖ ^ 2 / 2)) * F y ∂γY := by
  have hm1 : Measurable fun y : Yc => F (y.1 + g.c, y.2) := hF.comp ((measurable_fst.add_const _).prodMk measurable_snd)
  have hm2 : Measurable fun y : Yc => ENNReal.ofReal (Real.exp (g.lin y.1 - ‖g‖ ^ 2 / 2)) * F y :=
    (((g.lin_meas.comp measurable_fst).sub_const _).exp.ennreal_ofReal).mul hF
  rw [lintegral_prod_symm _ hm1.aemeasurable, lintegral_prod_symm _ hm2.aemeasurable]
  refine lintegral_congr fun η => ?_
  rw [g.cm (fun x => F (x, η)) (hF.comp (measurable_id.prodMk measurable_const))]
  exact lintegral_congr fun x => mul_comm _ _

/-- **Cameron–Martin 公式，对 `A` 的胞腔积分。** -/
theorem cm_lm (v : C → LS) (A : Finset C) : ∀ {F : (C → Yc) → ℝ≥0∞} (_ : Measurable F) (σ : C → Yc),
    (∫⋯∫⁻_A, (fun τ => F (sh v A τ)) ∂fun _ => γY) σ =
      (∫⋯∫⁻_A, (fun τ => ENNReal.ofReal (Real.exp (lw v A τ)) * F τ) ∂fun _ => γY) σ := by
  induction A using Finset.induction_on with
  | empty => intro F _ σ; simp [lw]; congr 1
  | insert c A hc ih =>
    intro F hF σ
    set u : (C → Yc) → C → Yc := fun τ => Function.update τ c ((τ c).1 + (v c).c, (τ c).2) with hu
    have hum : Measurable u := by
      refine measurable_pi_iff.2 fun d => ?_
      by_cases hd : d = c
      · subst hd
        have : (fun τ => u τ d) = fun τ : C → Yc => ((τ d).1 + (v d).c, (τ d).2) := by funext τ; simp [hu]
        rw [this]; exact ((measurable_pi_apply d).fst.add_const _).prodMk (measurable_pi_apply d).snd
      · have : (fun τ => u τ d) = fun τ : C → Yc => τ d := by funext τ; simp [hu, hd]
        rw [this]; exact measurable_pi_apply d
    have hsh : ∀ τ, sh v (insert c A) τ = u (sh v A τ) := fun τ => by
      funext d
      by_cases hd : d = c
      · subst hd; simp [sh, hu, hc]
      · simp [sh, hu, hd]
    have hW : Measurable fun τ => ENNReal.ofReal (Real.exp (lw v A τ)) := (lw_meas v A).exp.ennreal_ofReal
    have hshm : Measurable fun τ => F (sh v (insert c A) τ) := by
      refine hF.comp (measurable_pi_iff.2 fun d => ?_)
      unfold sh; split_ifs
      · exact ((measurable_pi_apply d).fst.add_const _).prodMk (measurable_pi_apply d).snd
      · exact measurable_pi_apply d
    have hm3 : Measurable fun τ => ENNReal.ofReal (Real.exp (lw v (insert c A) τ)) * F τ := (lw_meas v _).exp.ennreal_ofReal.mul hF
    rw [lmarginal_insert _ hshm hc, lmarginal_insert _ hm3 hc]
    set H : (C → Yc) → ℝ≥0∞ := ∫⋯∫⁻_A, (fun τ => ENNReal.ofReal (Real.exp (lw v A τ)) * F τ) ∂fun _ => γY with hH
    have hHm : Measurable H := (hW.mul hF).lmarginal _
    have e1 : ∀ y, (∫⋯∫⁻_A, (fun τ => F (sh v (insert c A) τ)) ∂fun _ => γY) (Function.update σ c y) =
        H (Function.update σ c (y.1 + (v c).c, y.2)) := fun y => by
      simp only [hsh]
      rw [ih (F := fun τ => F (u τ)) (hF.comp hum)]
      unfold H lmarginal
      refine lintegral_congr fun z => ?_
      have k1 : ∀ d ∈ A, Function.updateFinset (Function.update σ c y) A z d = Function.updateFinset (Function.update σ c (y.1 + (v c).c, y.2)) A z d := fun d hd => by
        simp [Function.updateFinset, hd]
      have k2 : lw v A (Function.updateFinset (Function.update σ c y) A z) = lw v A (Function.updateFinset (Function.update σ c (y.1 + (v c).c, y.2)) A z) :=
        Finset.sum_congr rfl fun d hd => by rw [k1 d hd]
      have k3 : u (Function.updateFinset (Function.update σ c y) A z) = Function.updateFinset (Function.update σ c (y.1 + (v c).c, y.2)) A z := by
        funext d
        by_cases hd : d = c
        · subst hd; simp [hu, Function.updateFinset, hc]
        · by_cases hdA : d ∈ A <;> simp [hu, Function.updateFinset, hd, hdA]
      simp only [k2, k3]
    have e2 : ∀ y, (∫⋯∫⁻_A, (fun τ => ENNReal.ofReal (Real.exp (lw v (insert c A) τ)) * F τ) ∂fun _ => γY) (Function.update σ c y) =
        ENNReal.ofReal (Real.exp ((v c).lin y.1 - ‖v c‖ ^ 2 / 2)) * H (Function.update σ c y) := fun y => by
      unfold H lmarginal
      rw [← lintegral_const_mul]
      · refine lintegral_congr fun z => ?_
        have k1 : Function.updateFinset (Function.update σ c y) A z c = y := by simp [Function.updateFinset, hc]
        simp only [lw, Finset.sum_insert hc, k1]
        rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
      · exact (hW.mul hF).comp measurable_updateFinset
    simp only [e1, e2]
    exact cm_one (v c) (F := fun y => H (Function.update σ c y)) (hHm.comp (measurable_update σ))

end Reveal

end ConformalPhi4
