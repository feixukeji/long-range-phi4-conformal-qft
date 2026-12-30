import ConformalPhi4.Point.Distance
import Mathlib.MeasureTheory.Integral.Pi

/-! 对 0 < 2Δ < 3，最近邻乘积乘任意 Schwartz 乘积绝对可积。 -/
open MeasureTheory Finset
open scoped SchwartzMap
namespace ConformalPhi4.Point
noncomputable section
open Flow.FC
set_option maxHeartbeats 1000000
variable {n : ℕ} {Δ : ℝ}

private def kernel (Δ : ℝ) : R3 → ℝ :=
  (Metric.ball (0:R3) 1).indicator fun z => ‖z‖ ^ (-(2*Δ))

private lemma kernel_meas (Δ : ℝ) : Measurable (kernel Δ) :=
  (measurable_norm.pow_const _).indicator measurableSet_ball

private lemma kernel_nn (Δ : ℝ) (x : R3) : 0 ≤ kernel Δ x :=
  Set.indicator_nonneg (fun z _ => by positivity) _

private lemma kernel_int (hu : 2*Δ < 3) : Integrable (kernel Δ) := by
  apply (integrable_indicator_iff measurableSet_ball).mpr
  refine integrableOn_ball_of_norm_le_rpow (by simp) (C := 1) (α := 2*Δ)
    (by simpa using hu) (ae_of_all _ fun x => ?_) (measurable_norm.pow_const _).aestronglyMeasurable
  rw [Real.norm_of_nonneg (by positivity),one_mul]

private lemma edge_sq (hl : 0 < Δ) (z : R3) : edge Δ z ^ 2 ≤ 1 + kernel Δ z := by
  rcases le_total 1 ‖z‖ with h|h
  · rw [edge,max_eq_left (Real.rpow_le_one_of_one_le_of_nonpos h (by linarith)),one_pow]
    exact le_add_of_nonneg_right (kernel_nn ..)
  by_cases he : ‖z‖ = 1
  · rw [edge,he,Real.one_rpow,max_self,one_pow]; exact le_add_of_nonneg_right (kernel_nn ..)
  rw [kernel,Set.indicator_of_mem (mem_ball_zero_iff.mpr (lt_of_le_of_ne h he))]
  rcases le_total 1 (‖z‖ ^ (-Δ)) with h|h
  · rw [edge,max_eq_right h,← Real.rpow_mul_natCast (norm_nonneg z),
      show -Δ * ↑(2:ℕ) = -(2*Δ) by push_cast; ring]
    exact le_add_of_nonneg_left zero_le_one
  rw [edge,max_eq_left h,one_pow]
  exact le_add_of_nonneg_right (by positivity)

private def major (Δ : ℝ) (f : 𝓢(R3,ℝ)) (y z : R3) :=
  |f z| + SchwartzMap.seminorm ℝ 0 0 f * kernel Δ (z-y)

private lemma major_nn (Δ : ℝ) (f : 𝓢(R3,ℝ)) (y z : R3) : 0 ≤ major Δ f y z :=
  add_nonneg (abs_nonneg _) (mul_nonneg (apply_nonneg _ _) (kernel_nn ..))

private lemma major_le (hl : 0 < Δ) (f : 𝓢(R3,ℝ)) (y z : R3) :
    |f z| * edge Δ (z-y)^2 ≤ major Δ f y z := by
  refine (mul_le_mul_of_nonneg_left (edge_sq hl _) (abs_nonneg _)).trans ?_
  rw [mul_add,mul_one]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (SchwartzMap.norm_le_seminorm ℝ f z) (kernel_nn ..))

def weighted (Δ : ℝ) (f : Fin n → 𝓢(R3,ℝ)) (x : Fin n → R3) :=
  |∏ i, f i (x i)| * envelope Δ x

lemma weighted_meas (Δ : ℝ) (f : Fin n → 𝓢(R3,ℝ)) : Measurable (weighted Δ f) :=
  (Finset.measurable_prod _ fun i _ => (f i).continuous.measurable.comp
    (measurable_pi_apply i)).norm.mul (envelope_meas ..)

lemma weighted_nn (Δ : ℝ) (f : Fin n → 𝓢(R3,ℝ)) (x) : 0 ≤ weighted Δ f x :=
  mul_nonneg (abs_nonneg _) (zero_le_one.trans (envelope_one ..))

private lemma extend_int (hu : 2*Δ < 3) (f : 𝓢(R3,ℝ)) (g : Fin n → 𝓢(R3,ℝ))
    (hg : Integrable (weighted Δ g)) (j : Fin n) :
    Integrable (fun x : Fin (n+1) → R3 =>
      major Δ f (x j.succ) (x 0) * weighted Δ g (fun i => x i.succ)) := by
  let A := SchwartzMap.seminorm ℝ 0 0 f
  let F := fun p : R3 × (Fin n → R3) => major Δ f (p.2 j) p.1 * weighted Δ g p.2
  have hm : Measurable F := by
    have hk : Measurable fun p : R3 × (Fin n → R3) => kernel Δ (p.1 - p.2 j) :=
      (kernel_meas _).comp (measurable_fst.sub ((measurable_pi_apply j).comp measurable_snd))
    exact (((f.continuous.measurable.comp measurable_fst).norm.add
      (hk.const_mul A)).mul ((weighted_meas _ _).comp measurable_snd))
  have hi (y) : Integrable (major Δ f y) :=
    f.integrable.norm.add (((kernel_int hu).comp_sub_right y).const_mul A)
  have hiF : Integrable F (volume.prod volume) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun x => (hi (x j)).mul_const (weighted Δ g x),?_⟩
    refine (hg.const_mul ((∫ z, |f z|) + A * ∫ z, kernel Δ z)).congr (ae_of_all _ fun x => ?_)
    have he (z) : ‖F (z,x)‖ = major Δ f (x j) z * weighted Δ g x :=
      Real.norm_of_nonneg (mul_nonneg (major_nn ..) (weighted_nn ..))
    simp only [he,integral_mul_const]
    congr 1
    unfold major
    have hf : Integrable (fun z => |f z|) := f.integrable.norm
    rw [integral_add hf (((kernel_int hu).comp_sub_right (x j)).const_mul A),
      integral_const_mul,integral_sub_right_eq_self]
  have h := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => R3) 0
  have h' := h.integrable_comp_of_integrable hiF
  refine h'.congr (ae_of_all _ fun x => ?_)
  change major Δ f (x ((0 : Fin (n+1)).succAbove j)) (x 0) *
    weighted Δ g (fun i => x ((0 : Fin (n+1)).succAbove i)) = _
  simp only [Fin.zero_succAbove]

theorem weighted_integrable (hl : 0 < Δ) (hu : 2*Δ < 3) (f : Fin n → 𝓢(R3,ℝ)) :
    Integrable (weighted Δ f) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      have he (x : Fin 1 → R3) : envelope Δ x = 1 := by
        simp [envelope,peak,Finset.univ_unique,edge_zero hl]
      have hi : Integrable (fun x : Fin 1 → R3 => ∏ i, f i (x i)) :=
        Integrable.fintype_prod (μ := fun _ => volume) (f := fun i => ⇑(f i))
          fun i => (f i).integrable
      unfold weighted
      simpa [he,Real.norm_eq_abs] using hi.norm
    let _ : NeZero n := ⟨hn⟩
    let g := fun i : Fin n => f i.succ
    let c := ((2:ℝ)^Δ)^n
    let B := fun (j : Fin n) (x : Fin (n+1) → R3) =>
      c * (major Δ (f 0) (x j.succ) (x 0) * weighted Δ g (fun i => x i.succ))
    have hc : 0 ≤ c := by unfold c; positivity
    have hi (j) : Integrable (B j) := (extend_int hu (f 0) g (ih g) j).const_mul c
    refine (integrable_finsetSum univ (fun i _ => hi i)).mono'
      (weighted_meas _ _).aestronglyMeasurable ?_
    filter_upwards [ae_conf (n+1)] with x hx
    obtain ⟨j,hj⟩ := envelope_step hl x hx
    have hn (i : Fin n) (_ : i ∈ univ) : 0 ≤ B i x :=
      mul_nonneg hc (mul_nonneg (major_nn ..) (weighted_nn ..))
    rw [Real.norm_of_nonneg (weighted_nn ..)]
    refine le_trans ?_ (single_le_sum hn (mem_univ j))
    let y := fun i : Fin n => x i.succ
    have hm := major_le hl (f 0) (x j.succ) (x 0)
    unfold weighted
    rw [Fin.prod_univ_succ,abs_mul]
    refine (mul_le_mul_of_nonneg_left hj (by positivity)).trans ?_
    change |f 0 (x 0)| * |∏ i, g i (y i)| * (c * _ * envelope Δ y) ≤
      c * (major Δ (f 0) (x j.succ) (x 0) * weighted Δ g y)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hm (weighted_nn ..)) hc)
    unfold weighted
    ring

end
end ConformalPhi4.Point
