import ConformalPhi4.UV.Marked.LaplaceIR

/-! 将紧支检验在每个中心拆成常数乘单位积分的核及一次差分。
回到前一放大层时，差分的 Lipschitz 常数多一个 L⁻¹。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
open Set Smear
open Abstract (scale scale_apply)
variable {R M K a b : ℝ} {f g : Test}

structure Lip (M : ℝ) (f : Test) : Prop where
  val : ∀ x, |f x| ≤ M
  diff : ∀ x y, |f x - f y| ≤ M * ‖x-y‖

lemma Lip.nonneg (h : Lip M f) : 0 ≤ M := (abs_nonneg _).trans (h.val 0)

lemma Lip.mono (h : Lip M f) (hM : M ≤ K) : Lip K f :=
  ⟨fun _ => (h.val _).trans hM,fun _ _ => (h.diff _ _).trans
    (mul_le_mul_of_nonneg_right hM (norm_nonneg _))⟩

lemma Lip.smul (h : Lip M f) (c : ℝ) : Lip (|c| * M) (c • f) := by
  constructor
  · intro x
    change |c*f x| ≤ _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h.val x) (abs_nonneg _)
  intro x y
  change |c*f x - c*f y| ≤ _
  rw [← mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.diff x y) (abs_nonneg _)

lemma lip_of_test (hf : BoundedTest R M f) : InBall R f ∧ Lip (3*M) f := by
  have hm := hf.2.1
  refine ⟨fun x hx => image_eq_zero_of_notMem_tsupport fun h =>
    not_lt.mpr (mem_closedBall_zero_iff.mp (hf.1 h)) hx,
    fun x => (hf.sup x).trans (by linarith),fun x y => ?_⟩
  have hd (i : Fin 3) (z : E3) (_ : z ∈ univ) : |(pd i (raw f) : E3 → ℝ) z| ≤ M := by
    rw [← pa_single]
    exact hf.2.2 _ (mem_mi.mpr (by fin_cases i <;> simp)) _
  refine (lip_conv convex_univ hd (mem_univ (WithLp.ofLp y)) (mem_univ (WithLp.ofLp x))).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact toLp_ge (WithLp.ofLp x-WithLp.ofLp y)

def kernel : Test := dTest 0

lemma kernel_apply (x : R3) : kernel x = ballBump.normed volume x := by
  change (dyadic 0 : E3 → ℝ) (WithLp.ofLp x) = _
  simp [dyadic,kernel0,euclid]

lemma kernel_ball : InBall 1 kernel := fun _ hx =>
  image_eq_zero_of_notMem_tsupport (f := dTest 0) fun h =>
    not_lt.mpr (mem_closedBall_zero_iff.mp (dTest_support 0 h)) hx

lemma kernel_lip : ∃ K, Lip K kernel := by
  obtain ⟨_,M,h⟩ := boundedTest_of_compact kernel_ball.compact
  exact ⟨_,(lip_of_test h).2⟩

lemma mass_kernel {l : ℝ} (hl : 0 < l) (x : R3) :
    (∫ y, l^3 * kernel (l • (x-y))) = 1 := by
  rw [integral_const_mul,integral_sub_left_eq_self (fun z => kernel (l • z)) volume x,
    Measure.integral_comp_smul volume (kernel : R3 → ℝ) l,
    show Module.finrank ℝ R3 = 3 by simp,abs_of_pos (by positivity),smul_eq_mul]
  simp_rw [kernel_apply]
  rw [ballBump.integral_normed,mul_one,mul_inv_cancel₀ (by positivity)]

def patch (l c : ℝ) (f : Test) (y : R3) : Test :=
  (show HasCompactSupport (fun x : R3 => kernel x * (c * f (y+l⁻¹ • x))) from
    kernel_ball.compact.mul_right).toSchwartzMap
      ((kernel.smooth ⊤).mul (contDiff_const.mul ((f.smooth ⊤).comp
        (show ContDiff ℝ _ (fun x : R3 => y + l⁻¹ • x) by fun_prop))))

def remainder (l c : ℝ) (f : Test) (y : R3) : Test :=
  (2:ℝ) • patch l c f y - (2*c*f y) • kernel

lemma patch_apply (l c : ℝ) (f : Test) (y x : R3) :
    patch l c f y x = kernel x * (c * f (y+l⁻¹ • x)) := rfl

lemma rem_apply (l c : ℝ) (f : Test) (y x : R3) :
    remainder l c f y x = (2*c) * (kernel x * (f (y+l⁻¹ • x)-f y)) := by
  change 2*(kernel x * (c*f (y+l⁻¹ • x))) - 2*c*f y*kernel x = _
  ring

lemma patch_ball (l c : ℝ) (f : Test) (y : R3) : InBall 1 (patch l c f y) :=
  fun x hx => by rw [patch_apply,kernel_ball x hx,zero_mul]

lemma rem_ball (l c : ℝ) (f : Test) (y : R3) : InBall 1 (remainder l c f y) :=
  fun x hx => by rw [rem_apply,kernel_ball x hx,zero_mul,mul_zero]

lemma rem_lip (hk : Lip K kernel) (hf : Lip M f) {l c : ℝ} (hl : 0 < l) (hc : 0 ≤ c)
    (y : R3) : Lip (4*c*K*l⁻¹*M) (remainder l c f y) := by
  have hK := hk.nonneg
  have hM := hf.nonneg
  let D := fun x : R3 => f (y+l⁻¹ • x)-f y
  have hn (x : R3) (hx : ‖x‖ ≤ 1) : |D x| ≤ M*l⁻¹ := by
    refine (hf.diff _ _).trans ?_
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hx) hM
  have hd (x z : R3) : |D x - D z| ≤ M*(l⁻¹ * ‖x-z‖) := by
    unfold D
    rw [sub_sub_sub_cancel_right]
    refine (hf.diff _ _).trans_eq ?_
    rw [add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity)]
  have hb (x z : R3) (hx : ‖x‖ ≤ 1) : |remainder l c f y x - remainder l c f y z| ≤
      4*c*K*l⁻¹*M * ‖x-z‖ := by
    rw [rem_apply,rem_apply,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*c)]
    have he : kernel x * D x - kernel z * D z =
        (kernel x-kernel z)*D x + kernel z*(D x-D z) := by ring
    change 2*c * |kernel x * D x - kernel z * D z| ≤ _
    rw [he]
    refine (mul_le_mul_of_nonneg_left (abs_add_le ..) (by positivity : 0 ≤ 2*c)).trans ?_
    rw [abs_mul,abs_mul]
    exact (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul (hk.diff x z) (hn x hx) (abs_nonneg _) (by positivity))
      (mul_le_mul (hk.val z) (hd x z) (abs_nonneg _) hK)) (by positivity : 0 ≤ 2*c)).trans_eq
        (by ring)
  constructor
  · intro x
    by_cases hx : ‖x‖ ≤ 1
    · rw [rem_apply,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*c),abs_mul]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul (hk.val x) (hn x hx)
        (abs_nonneg _) hK) (by positivity : 0 ≤ 2*c)).trans ?_
      nlinarith only [show 0 ≤ c*K*l⁻¹*M by positivity]
    rw [rem_ball _ _ _ _ x (lt_of_not_ge hx),abs_zero]; positivity
  intro x z
  by_cases hx : ‖x‖ ≤ 1
  · exact hb x z hx
  by_cases hz : ‖z‖ ≤ 1
  · rw [abs_sub_comm,norm_sub_rev]; exact hb z x hz
  rw [rem_ball _ _ _ _ x (lt_of_not_ge hx),rem_ball _ _ _ _ z (lt_of_not_ge hz),sub_zero,abs_zero]
  positivity

end
end ConformalPhi4.Flow.FC.UV.Marked
