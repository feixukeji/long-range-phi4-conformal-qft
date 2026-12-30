import ConformalPhi4.Limit.Input
import ConformalPhi4.Volume.Unfold
import ConformalPhi4.WardCut3

/-! §6.1 两个生成元在裸坐标的光滑截断和散度。 -/
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Classical
open Ward1 (BC VF)

variable {a : ℝ} (ha : 0 < a) (α : ℝ) (b : R3)

def cellWeight (a : ℝ) (x : E3) : ℝ := if euclid x ∈ cell a then 1 else 0

lemma cellWeight_nonneg (a : ℝ) (x) : 0 ≤ cellWeight a x := by unfold cellWeight; split <;> simp

include ha in
lemma cellWeight_bc : BC (cellWeight a) := by
  refine ⟨Measurable.ite (euclid.continuous.measurable (Volume.cell_meas a))
    measurable_const measurable_const,⟨1,fun x => ?_⟩,⟨a/2,fun x hx => ?_⟩⟩
  · unfold cellWeight; split <;> simp
  · refine if_neg fun h => hx.not_ge ?_
    refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ a / 2)).mpr fun i => ?_
    exact abs_le.mpr ⟨(h i).1,(h i).2.le⟩

def gen (ν : Fin 3) (x : E3) :=
  (α + 2 * ⟪b,euclid x⟫) * x ν - ‖euclid x‖^2 * b ν

lemma gen_smooth (ν : Fin 3) : ContDiff ℝ ∞ (gen α b ν) :=
  (contDiff_const.add (contDiff_const.mul (contDiff_const.inner ℝ euclid.contDiff))).mul
    (contDiff_apply ℝ ℝ ν) |>.sub ((euclid.contDiff.norm_sq (𝕜 := ℝ)).mul contDiff_const)

lemma gen_diagonal (ν : Fin 3) (x : E3) :
    fderiv ℝ (gen α b ν) x (Pi.single ν 1) = α + 2 * ⟪b,euclid x⟫ := by
  have h₁ := ((innerSL ℝ b).hasFDerivAt (x := euclid x)).comp x euclid.toContinuousLinearMap.hasFDerivAt
  have h₂ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) ν).hasFDerivAt (x := x)
  have h₃ := euclid.toContinuousLinearMap.hasFDerivAt (x := x) |>.norm_sq
  have h := ((((h₁.const_mul 2).const_add α).mul h₂).sub (h₃.mul_const (b ν)))
  have he : euclid (Pi.single ν 1) = EuclideanSpace.single ν 1 := by
    ext i
    simp [euclid,PiLp.single_apply]
  have hd : fderiv ℝ (gen α b ν) x = _ := h.fderiv
  rw [hd]
  simp [he,EuclideanSpace.inner_single_right]
  ring

def window : ContDiffBump (0:R3) := ⟨a/6,a/5,by positivity,by linarith⟩

def truncated (ν : Fin 3) (x : E3) := window ha (euclid x) * gen α b ν x
def sigma (x : E3) :=
  (∑ ν, fderiv ℝ (truncated ha α b ν) x (Pi.single ν 1)) / 3

lemma truncated_smooth (ν) : ContDiff ℝ ∞ (truncated ha α b ν) :=
  ((window ha).contDiff.comp euclid.contDiff).mul (gen_smooth α b ν)

lemma truncated_cs (ν) : HasCompactSupport (truncated ha α b ν) :=
  ((window ha).hasCompactSupport.comp_homeomorph euclid.toHomeomorph).mul_right

theorem truncated_inside {x : E3} (hx : ‖euclid x‖ ≤ a/8) :
    (∀ ν, truncated ha α b ν x = gen α b ν x) ∧ sigma ha α b x = α + 2 * ⟪b,euclid x⟫ := by
  have hi : euclid x ∈ Metric.ball 0 (window ha).rIn := by
    rw [Metric.mem_ball,dist_zero_right]
    change _ < a/6
    linarith
  have h (ν) : truncated ha α b ν =ᶠ[𝓝 x] gen α b ν := by
    filter_upwards [(euclid.continuous.tendsto x).eventually
      ((window ha).eventuallyEq_one_of_mem_ball hi)] with y hy
    change window ha (euclid y) = 1 at hy
    rw [truncated,hy,one_mul]
  refine ⟨fun ν => (h ν).eq_of_nhds,?_⟩
  simp only [sigma,fun ν => (h ν).fderiv_eq (𝕜 := ℝ),gen_diagonal,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

theorem truncated_outside {x : E3} (hx : a/4 ≤ ‖euclid x‖) :
    sigma ha α b x = 0 ∧ ∀ ν, truncated ha α b ν x = 0 := by
  have h (ν) : truncated ha α b ν =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(euclid.continuous.norm.tendsto x).eventually
      (lt_mem_nhds (by linarith : a/5 < ‖euclid x‖))] with y hy
    have he : (window ha).rOut ≤ dist (euclid y) 0 := by rw [dist_zero_right]; exact le_of_lt hy
    rw [truncated,(window ha).zero_of_le_dist he,zero_mul]
  exact ⟨by simp [sigma,fun ν => (h ν).fderiv_eq (𝕜 := ℝ)],fun ν => (h ν).eq_of_nhds⟩

theorem truncated_vf : VF (truncated ha α b) (sigma ha α b) (cellWeight a) := by
  refine ⟨fun ν => (truncated_smooth ha α b ν).of_le (by simp),truncated_cs ha α b,
    ?_,?_,fun x => by unfold sigma; ring,fun x hx => ?_⟩
  · exact (continuous_finsetSum _ (fun ν _ =>
      ((truncated_smooth ha α b ν).continuous_fderiv (by simp)).clm_apply continuous_const)).div_const _
  · refine HasCompactSupport.intro (isCompact_closedBall 0 (a/4)) fun x hx => ?_
    rw [Metric.mem_closedBall,dist_zero_right,not_le] at hx
    exact (truncated_outside ha α b (hx.le.trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      fun i => PiLp.norm_apply_le (euclid x) i))).1
  · apply truncated_outside
    by_contra! h
    apply hx
    refine if_pos fun i => ?_
    have hi := abs_le.mp (show |euclid x i| ≤ ‖euclid x‖ from PiLp.norm_apply_le (euclid x) i)
    exact ⟨by linarith,by linarith⟩

lemma gen_scaled {Λ : ℝ} (hΛ : 0 < Λ) (x : E3) (ν) :
    gen α (Λ⁻¹ • b) ν x = Λ *
      (α • (Λ⁻¹ • euclid x) + xi b (Λ⁻¹ • euclid x)) ν := by
  simp only [gen,xi,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,
    inner_smul_left,inner_smul_right,conj_trivial,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hΛ).le]
  change _ * (euclid x ν) - _ = _
  field_simp
  ring

end
end ConformalPhi4.Limit
