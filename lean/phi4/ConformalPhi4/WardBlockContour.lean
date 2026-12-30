import ConformalPhi4.WardBlockBalance

/-! Periodic directional jets and a derivative in a complex disk. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins Cluster
open Dynamics FSp JetN
set_option maxHeartbeats 600000
set_option maxRecDepth 2800
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g m C B}
  {a : ℕ} [NeZero a] {n : ℕ} {y : Blk} {X : Finset Blk}
open Real
namespace DiscJet

def angular : Measure ℝ := volume.restrict (Set.Ioc 0 (2*π))
instance : IsFiniteMeasure angular := by unfold angular; infer_instance

def weight (θ : ℝ) : ℂ :=
  (2*π*Complex.I : ℂ)⁻¹ * (deriv (circleMap 0 1) θ * (1/(circleMap 0 1 θ-0)^2))

lemma weight_norm (θ : ℝ) : ‖weight θ‖ = (2*π)⁻¹ := by
  simp [weight,deriv_circleMap,norm_circleMap_zero,abs_of_pos pi_pos]

lemma unit (θ : ℝ) : circleMap 0 1 θ ∈ Metric.closedBall (0:ℂ) 1 := by
  simp [Metric.mem_closedBall,norm_circleMap_zero]

lemma formula {G : ℂ → ℂ} (hg : DifferentiableOn ℂ G (Metric.closedBall 0 1)) :
    deriv G 0 = ∫ θ, weight θ * G (circleMap 0 1 θ) ∂angular := by
  have h := hg.deriv_eq_smul_circleIntegral one_pos
  rw [circleIntegral,intervalIntegral.integral_of_le (by positivity)] at h
  simp only [smul_eq_mul] at h
  have hn : (2*π*Complex.I:ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
  rw [← inv_mul_cancel_left₀ hn (deriv G 0),← h,← integral_const_mul]
  simp only [mul_assoc,angular,weight]

variable {h κ b : ℝ} {Y : Finset (Site a)} {φ f : Sm}

lemma regulator (hk : 0 ≤ κ) (Y : Finset (Site a)) (φ f : Sm) {s t : ℝ}
    (ht : t ∈ Metric.ball s 1) :
    reg κ Y (φ+t • f) ≤ reg κ Y (φ+(s-1) • f) + reg κ Y (φ+(s+1) • f) := by
  let T := block 0 ∘ (rep : Site a → Grid)
  have ht' : Set.InjOn T Y := fun i _ j _ hh =>
    (reduce_rep i).symm.trans ((congrArg (reduce a) (congrArg Blk.pos hh)).trans (reduce_rep j))
  let R := restrictSmooth 6 (by decide) (Y.image T)
  have he (r : ℝ) : reg κ Y (φ+r • f) = largeReg κ (R φ + r • R f) := by
    rw [← map_smul,← map_add,largeReg_restrictSmooth,prod_image ht']; rfl
  simp_rw [he]
  exact largeReg_line hk _ _ (by simpa only [Metric.mem_ball,Real.dist_eq] using ht)

def cost (G : ℂ → Sm → ℂ) (κ : ℝ) (Y : Finset (Site a)) (φ f : Sm) (θ : ℝ) :=
  Jn 9 (along (G (circleMap 0 1 θ)) φ f) 0 / reg κ Y φ

variable {G : ℂ → Sm → ℂ}
    (hg : ∀ ψ ∈ periodicSet a,
      DifferentiableOn ℂ (fun z => G z ψ) (Metric.closedBall 0 1))
    (hk : 0 ≤ κ) (hb : 0 ≤ b)
    (hj : ∀ θ, JetBd h κ Y (G (circleMap 0 1 θ)) b)
    (hp : φ ∈ periodicSet a) (hf : Direction h Y f)

include hg hk hb hj hp hf in
theorem line :
    let H := along (fun ψ => deriv (fun z => G z ψ) 0) φ f
    ContDiff ℝ 9 H ∧ Integrable (cost G κ Y φ f) angular ∧
      Jn 9 H 0 / reg κ Y φ ≤ (2*π)⁻¹ * ∫ θ, cost G κ Y φ f θ ∂angular := by
  intro H
  let u (θ : ℝ) := along (G (circleMap 0 1 θ)) φ f
  let V (θ : ℝ) (t : ℝ) := weight θ * u θ t
  have hm (t : ℝ) : Measurable fun θ => u θ t := by
    apply Continuous.measurable
    exact (hg _ (hf.line hp t)).continuousOn.comp_continuous (by fun_prop) unit
  have hd (θ) : ContDiff ℝ 9 (u θ) := (hj θ φ hp f hf).1
  have hw : Measurable weight := by
    unfold weight
    simp only [deriv_circleMap]
    fun_prop
  have h₁ (t) : Measurable fun θ => V θ t := hw.mul (hm t)
  have h₂ (θ) : ContDiff ℝ 9 (V θ) := contDiff_const.mul (hd θ)
  have h₃ (s : ℝ) : ∃ w : ℝ → ℝ, Integrable w angular ∧ ∀ θ, ∀ t ∈ Metric.ball s 1,
      Jn 9 (V θ) t ≤ w θ := by
    refine ⟨_,integrable_const ((2*π)⁻¹ * (b * (reg κ Y (φ+(s-1) • f) +
      reg κ Y (φ+(s+1) • f)))), fun θ t ht => ?_⟩
    rw [show V θ = fun t => weight θ * u θ t from rfl,Jn_smul,weight_norm]
    exact mul_le_mul_of_nonneg_left (((hj θ).at_time hp hf t).trans
      (mul_le_mul_of_nonneg_left (regulator hk Y φ f ht) hb)) (by positivity)
  have he : H = fun t => ∫ θ, V θ t ∂angular := funext fun t => formula (hg _ (hf.line hp t))
  rw [he]
  have hi : Integrable (fun θ => Jn 9 (u θ) 0) angular := by
    have hme : Measurable fun θ => Jn 9 (u θ) 0 := by
      unfold Jn
      exact Finset.measurable_sum _ fun i hi =>
        (meas_iter hm hd i (Nat.lt_succ_iff.mp (mem_range.mp hi)) 0).norm.div_const _
    refine (integrable_const (b * reg κ Y φ)).mono' hme.aestronglyMeasurable ?_
    exact ae_of_all _ fun θ => by
      rw [Real.norm_of_nonneg (Jn_nonneg ..)]; exact (hj θ _ hp _ hf).2
  refine ⟨(iter_integral h₁ h₂ h₃).1,hi.div_const _,?_⟩
  have ht := Jn_integral_le h₁ h₂ h₃ 0 (hi.const_mul (2*π)⁻¹) (fun θ => by
    rw [show V θ = fun t => weight θ * u θ t from rfl,Jn_smul,weight_norm])
  rw [integral_const_mul] at ht
  unfold cost
  rw [integral_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right ht (reg_pos ..).le

end DiscJet
end
end ConformalPhi4.Volume
