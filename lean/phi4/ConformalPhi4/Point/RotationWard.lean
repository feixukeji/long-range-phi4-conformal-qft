import ConformalPhi4.Point.Stationary
import ConformalPhi4.Limit.LaplaceTaylor

/-! 对平移后的特殊共形生成元取中心差分，再交换两个方向相减。
伸缩项与零阶项同时相消，留下旋转生成元。 -/
open MeasureTheory
open scoped RealInnerProductSpace SchwartzMap
namespace ConformalPhi4.Point
noncomputable section
open Flow.FC Limit
set_option maxHeartbeats 1100000

variable {ν : Law} {Δ : ℝ} {f k : Test}

def spin (a b x : R3) := ⟪a,x⟫ • b - ⟪b,x⟫ • a

private lemma shift_cs (a : R3) (hf : HasCompactSupport f) :
    HasCompactSupport (shiftTest a f) := hf.comp_homeomorph (Homeomorph.subRight a)

private def moved (Δ : ℝ) (a b : R3) (f : Test) :=
  shiftTest (-a) (direction Δ 0 b (shiftTest a f))

private lemma moved_cs (Δ : ℝ) (a b : R3) (hf : HasCompactSupport f) :
    HasCompactSupport (moved Δ a b f) :=
  shift_cs _ (direction_compact _ _ _ (shift_cs _ hf))

private lemma moved_apply (Δ : ℝ) (a b : R3) (hf : HasCompactSupport f) (x : R3) :
    moved Δ a b f x = - fderiv ℝ f x (xi b (x+a)) +
      2 * (Δ - Module.finrank ℝ R3) * ⟪b, x+a⟫ * f x := by
  have hd : fderiv ℝ (shiftTest a f) (x+a) = fderiv ℝ f x := by
    have ht := ((hasFDerivAt_id (𝕜 := ℝ) (x+a)).sub_const a)
    have hh := (f.differentiableAt (x := id (x+a) - a)).hasFDerivAt.comp (x+a) ht
    change fderiv ℝ (shiftTest a f) (x+a) =
      (fderiv ℝ f x).comp (ContinuousLinearMap.id ℝ R3)
    have he := hh.fderiv
    simp only [id_eq,add_sub_cancel_right] at he
    exact he
  change direction Δ 0 b (shiftTest a f) (x - -a) = _
  rw [sub_neg_eq_add,direction_apply _ _ _ (shift_cs a hf),dual_special,deltaStar,hd]
  simp [shiftTest]

private lemma moved_ward (tr : ∀ a, Invariant ν (shiftTest a)) (hw : DExpWard Δ ν)
    (hf : HasCompactSupport f) (a b : R3) : mixedMoment ν f (moved Δ a b f) = 0 := by
  let u := shiftTest a f
  let v := direction Δ 0 b u
  have h := hw.2 b u v (shift_cs a hf) (fun x =>
    (direction_apply Δ 0 b (shift_cs a hf) x).trans (dual_special ..))
  have he : shiftTest (-a) u = f := by ext; simp [u,shiftTest]
  have hm : Measurable (fun φ : Field R3 => φ v * Real.exp (φ u)) :=
    (FieldBorel.cont_ev v).measurable.mul (FieldBorel.cont_ev u).measurable.exp
  rw [← (show ν.map (act (shiftTest (-a))) = ν from tr (-a)),
    integral_map (act_meas _).aemeasurable hm.aestronglyMeasurable] at h
  change mixedMoment ν (shiftTest (-a) u) (moved Δ a b f) = 0 at h
  rwa [he] at h

private lemma skew (Δ : ℝ) (a b : R3) (hf : HasCompactSupport f) (x : R3) :
    moved Δ a b f x - moved Δ (-a) b f x - (moved Δ b a f x - moved Δ (-b) a f x) =
      8 * fderiv ℝ f x (spin a b x) := by
  simp only [moved_apply Δ _ _ hf,xi,spin,norm_add_sq_real,norm_neg,inner_add_right,
    inner_neg_right,real_inner_comm x a,real_inner_comm x b,real_inner_comm b a,
    map_add,map_sub,map_smul,map_neg,smul_eq_mul]
  ring

variable [IsProbabilityMeasure ν]

/-- 任意简单反对称算子的 Ward 恒等式。 -/
theorem rotation_ward (tr : ∀ a, Invariant ν (shiftTest a)) (hw : DExpWard Δ ν)
    (hf : HasCompactSupport f) (a b : R3) (c : ℝ)
    (hk : ∀ x, k x = c * fderiv ℝ f x (spin a b x)) : mixedMoment ν f k = 0 := by
  let w := fun u v => moved Δ u v f
  have he : k = (c / 8) • ((w a b - w (-a) b) - (w b a - w (-b) a)) := by
    ext x
    simp only [hk,w,smul_apply,sub_apply,smul_eq_mul,skew Δ a b hf]
    ring
  let G := fun u v (φ : Field R3) => φ (w u v) * Real.exp (φ f)
  have hi (u v) : Integrable (G u v) ν := mixed_int hw.1 hf (moved_cs Δ u v hf)
  have hz (u v) : (∫ φ, G u v φ ∂ν) = 0 := moved_ward tr hw hf u v
  have hp (φ : Field R3) : φ k * Real.exp (φ f) =
      c / 8 * ((G a b φ - G (-a) b φ) - (G b a φ - G (-b) a φ)) := by
    rw [he,map_smul,smul_eq_mul,map_sub,map_sub,map_sub]
    unfold G
    ring
  unfold mixedMoment
  simp_rw [hp]
  have ii (u v) : Integrable (fun φ => G u v φ - G (-u) v φ) ν := (hi u v).sub (hi (-u) v)
  rw [integral_const_mul,integral_sub (ii a b)
    (ii b a),integral_sub (hi a b) (hi (-a) b),
    integral_sub (hi b a) (hi (-b) a),hz,hz,hz,hz]
  ring

end
end ConformalPhi4.Point
