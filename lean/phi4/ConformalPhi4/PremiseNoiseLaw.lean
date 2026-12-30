import ConformalPhi4.PremiseNoiseJoint
import ConformalPhi4.BMSEstimates

/-! The local finite noise sums assembled into a smooth Gaussian field. -/

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff

namespace ConformalPhi4.Flow.FC

open Tiling ConformalPhi4.Lattice Reveal

noncomputable def pointBlock (i : ℕ) (x : E3) : Blk :=
  ⟨i, fun j => ⌊x j + 1 / 2⌋⟩

theorem mem_cb_pointBlock (i : ℕ) (x : E3) : x ∈ cb (pointBlock i x) := by
  intro j
  have hlo := Int.floor_le (x j + 1 / 2)
  have hhi := Int.lt_floor_add_one (x j + 1 / 2)
  change ((⌊x j + 1 / 2⌋ : ℤ) : ℝ) - 1 / 2 ≤ x j ∧ x j < ((⌊x j + 1 / 2⌋ : ℤ) : ℝ) + 1 / 2
  constructor <;> linarith

private theorem near_pointBlock {i : ℕ} {x y : E3} (hy : y ∈ Metric.ball x 1) :
    (pointBlock i y).pos ∈ box (pointBlock i x).pos 1 := by
  apply mem_box.2
  intro j
  have hx₁ := (mem_cb_pointBlock i x j).1
  have hx₂ := (mem_cb_pointBlock i x j).2
  have hy₁ := (mem_cb_pointBlock i y j).1
  have hy₂ := (mem_cb_pointBlock i y j).2
  have hnorm : ‖y - x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  have hd := (norm_le_pi_norm (y - x) j).trans_lt hnorm
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt] at hd
  have hlo : (-2 : ℤ) < (pointBlock i y).pos j - (pointBlock i x).pos j := by
    exact_mod_cast (show (-2 : ℝ) < ((pointBlock i y).pos j : ℝ) - (pointBlock i x).pos j by linarith)
  have hhi : (pointBlock i y).pos j - (pointBlock i x).pos j < (2 : ℤ) := by
    exact_mod_cast (show ((pointBlock i y).pos j : ℝ) - (pointBlock i x).pos j < 2 by linarith)
  exact abs_le.2 ⟨by omega, by omega⟩

variable (D : CD) (P : CPar) {L : ℕ} (hL : Odd L) (h180 : 180 ≤ L) (i : ℕ)

private noncomputable def NzValue (sample : (Nz D P hL h180 i).Ω) (x : E3) : ℝ :=
  let N := Nz D P hL h180 i
  let r := (L : ℝ) ^ i
  r ^ D.Δ * (N.fs (N.nr (pointBlock i x)) sample : E3 → ℝ) (r • x)

private theorem NzValue_eq_of_subset (sample : (Nz D P hL h180 i).Ω) (x : E3) (A : Finset Pos)
    (hA : (Nz D P hL h180 i).nr (pointBlock i x) ⊆ A) :
    let r := (L : ℝ) ^ i
    NzValue D P hL h180 i sample x = r ^ D.Δ * ((Nz D P hL h180 i).fs A sample : E3 → ℝ) (r • x) := by
  classical
  let N := Nz D P hL h180 i
  let b := pointBlock i x
  have hfilter : A.filter (fun a => a ∈ N.nr b) = N.nr b := by
    exact subset_antisymm (fun a ha => (mem_filter.1 ha).2) (fun a ha => mem_filter.2 ⟨hA ha, ha⟩)
  have hb : b.lev = i := rfl
  have hpx := N.fs_filter («ω» := sample) (x := b) (S := A) (fun a => a ∈ N.nr b)
    (fun a _ ha => (N.mem_nr b a).2 (N.supp_lev hb ha))
  rw [hfilter] at hpx
  have he := (fsp P L hL).evj_le (mem_cb_pointBlock i x)
    (N.fs A sample - N.fs (N.nr b) sample)
  change |(fsp P L hL).evj b.lev x (N.fs A sample - N.fs (N.nr b) sample)| ≤
    (fsp P L hL).h * (fld P L hL).p b (N.fs A sample - N.fs (N.nr b) sample) at he
  rw [hpx, mul_zero, abs_nonpos_iff, map_sub, sub_eq_zero, hb] at he
  have hp : (0 : ℝ) < L := by exact_mod_cast hL.pos
  change (L : ℝ) ^ ((i : ℝ) * P.dφ) * (N.fs A sample : E3 → ℝ) ((L : ℝ) ^ i • x) =
    (L : ℝ) ^ ((i : ℝ) * P.dφ) * (N.fs (N.nr b) sample : E3 → ℝ) ((L : ℝ) ^ i • x) at he
  have heq := mul_left_cancel₀ (Real.rpow_pos_of_pos hp ((i : ℝ) * P.dφ)).ne' he
  change ((L : ℝ) ^ i) ^ D.Δ * (N.fs (N.nr b) sample : E3 → ℝ) ((L : ℝ) ^ i • x) =
    ((L : ℝ) ^ i) ^ D.Δ * (N.fs A sample : E3 → ℝ) ((L : ℝ) ^ i • x)
  exact congrArg (((L : ℝ) ^ i) ^ D.Δ * ·) heq.symm

/-- The locally finite sum of cells is a globally smooth field in normalized coordinates. -/
noncomputable def normalizedNzFull (sample : (Nz D P hL h180 i).Ω) : Sm :=
  ⟨NzValue D P hL h180 i sample, by
    classical
    change ContDiff ℝ ∞ (NzValue D P hL h180 i sample)
    rw [contDiff_iff_contDiffAt]
    intro x
    let N := Nz D P hL h180 i
    let B := (box (pointBlock i x).pos 1).image (Blk.mk i)
    let A := B.biUnion N.nr
    let r := (L : ℝ) ^ i
    have hf := (sm (scl (r ^ D.Δ) r (N.fs A sample))).contDiffAt (x := x)
    refine hf.congr_of_eventuallyEq (Metric.eventually_nhds_iff_ball.2 ⟨1, zero_lt_one, ?_⟩)
    intro y hy
    have hb : pointBlock i y ∈ B := mem_image.2 ⟨(pointBlock i y).pos, near_pointBlock hy, rfl⟩
    exact NzValue_eq_of_subset D P hL h180 i sample y A (fun a ha => mem_biUnion.2 ⟨_, hb, ha⟩)⟩

theorem normalizedNzFull_eq (sample : (Nz D P hL h180 i).Ω) (x : E3) (A : Finset Pos)
    (hA : (Nz D P hL h180 i).nr (pointBlock i x) ⊆ A) :
    (normalizedNzFull D P hL h180 i sample : E3 → ℝ) x =
      ((L : ℝ) ^ i) ^ D.Δ * ((Nz D P hL h180 i).fs A sample : E3 → ℝ) ((L : ℝ) ^ i • x) :=
  NzValue_eq_of_subset D P hL h180 i sample x A hA

theorem normalizedNzFull_measurable : Measurable (normalizedNzFull D P hL h180 i) := by
  refine meas_iff.2 fun x => ?_
  exact measurable_const.mul ((ev_meas_at ((L : ℝ) ^ i • x)).comp ((Nz D P hL h180 i).fs_meas _))

theorem normalizedNzFull_gaussian :
    IsGaussianProcess (fun x sample => (normalizedNzFull D P hL h180 i sample : E3 → ℝ) x) (Nz D P hL h180 i).P := by
  classical
  refine ⟨fun I => ?_⟩
  let N := Nz D P hL h180 i
  let r := (L : ℝ) ^ i
  let A := I.biUnion fun x => N.nr (pointBlock i x)
  have hg := ((Nz_isGaussianProcess D P hL h180 i A).comp_right (fun x : E3 => r • x)).smul
    (fun _ => r ^ D.Δ)
  refine (hg.hasGaussianLaw I).congr (Filter.Eventually.of_forall fun sample => ?_)
  funext x
  exact (normalizedNzFull_eq D P hL h180 i sample x A (fun a ha => mem_biUnion.2 ⟨_, x.property, ha⟩)).symm

theorem normalizedNzFull_centered (x : E3) :
    ∫ sample, (normalizedNzFull D P hL h180 i sample : E3 → ℝ) x ∂(Nz D P hL h180 i).P = 0 := by
  let N := Nz D P hL h180 i
  simp_rw [normalizedNzFull_eq D P hL h180 i _ x (N.nr (pointBlock i x)) subset_rfl]
  rw [integral_const_mul]
  exact mul_eq_zero_of_right _ (Nz_integral_eval D P hL h180 i _ _)

/-- The layer covariance in its normalized coordinates, including the first shell. -/
noncomputable def noiseGamma (D : CD) (L i : ℕ) (z : E3) : ℝ :=
  let r := (L : ℝ) ^ i
  r ^ (2 * D.Δ) * ∫ τ in CD.Tl L i, ∫ y : E3,
    (D.S τ : E3 → ℝ) (r • z - y) * (D.S τ : E3 → ℝ) (-y)

theorem normalizedNzFull_covariance (x y : E3) :
    ∫ sample, (normalizedNzFull D P hL h180 i sample : E3 → ℝ) x *
      (normalizedNzFull D P hL h180 i sample : E3 → ℝ) y ∂(Nz D P hL h180 i).P =
      noiseGamma D L i (x - y) := by
  classical
  let N := Nz D P hL h180 i
  let A := N.nr (pointBlock i x) ∪ N.nr (pointBlock i y)
  let r := (L : ℝ) ^ i
  have hr : 0 < r := pow_pos (by exact_mod_cast hL.pos) _
  have hs : (r ^ D.Δ) ^ 2 = r ^ (2 * D.Δ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, mul_comm D.Δ]
    norm_num
  have he (sample : N.Ω) : (normalizedNzFull D P hL h180 i sample : E3 → ℝ) x *
      (normalizedNzFull D P hL h180 i sample : E3 → ℝ) y =
      r ^ (2 * D.Δ) * ((N.fs A sample : E3 → ℝ) (r • x) * (N.fs A sample : E3 → ℝ) (r • y)) := by
    rw [normalizedNzFull_eq D P hL h180 i sample x A subset_union_left,
      normalizedNzFull_eq D P hL h180 i sample y A subset_union_right]
    change (r ^ D.Δ * _) * (r ^ D.Δ * _) = _
    rw [← hs]
    ring
  simp_rw [he]
  rw [integral_const_mul]
  have hcross := Nz_integral_eval_mul D P hL h180 i A (r • x) (r • y)
  dsimp only at hcross
  change _ * (∫ sample, ((Nz D P hL h180 i).fs A sample : E3 → ℝ) (r • x) *
    ((Nz D P hL h180 i).fs A sample : E3 → ℝ) (r • y) ∂(Nz D P hL h180 i).P) = _
  rw [hcross, selectedNz_kernel_inner D P hL h180 (i := i) rfl (mem_cb_pointBlock i x) y A subset_union_left,
    noiseGamma]
  congr 1
  refine setIntegral_congr_fun (CD.Tl_meas i) fun τ hτ => ?_
  have hp := CD.Tl_pos hL.pos hτ
  have hxy := shellCovariance_slice D hp (r • x) (r • y)
  have hz := shellCovariance_slice D hp (r • (x - y)) 0
  rw [← smul_sub] at hxy
  simp only [sub_zero, zero_sub] at hz
  exact hxy.trans hz.symm

/-- The normalized smooth noise law at all layers. -/
noncomputable def fluctuationLawOfNoise {K₁ ε : ℝ} {σ : ℕ} (C : BMS.CovarianceData K₁ σ L ε)
    (hC : ∀ x, (C.Γ : E3 → ℝ) x = noiseGamma D L i x) : BMS.FluctuationLaw C := by
  let N := Nz D P hL h180 i
  let F := normalizedNzFull D P hL h180 i
  have hm : Measurable F := normalizedNzFull_measurable D P hL h180 i
  refine ⟨N.P.map F, Measure.isProbabilityMeasure_map hm.aemeasurable, ⟨?_⟩, ?_, ?_⟩
  · intro I
    refine ⟨?_⟩
    have hI : Measurable (fun φ : Sm => I.restrict (φ : E3 → ℝ)) :=
      measurable_pi_lambda _ fun x => ev_meas_at x
    rw [Measure.map_map hI hm]
    exact ((normalizedNzFull_gaussian D P hL h180 i).hasGaussianLaw I).isGaussian_map
  · intro x
    rw [integral_map hm.aemeasurable (ev_meas_at x).aestronglyMeasurable]
    exact normalizedNzFull_centered D P hL h180 i x
  · intro x y
    have hxy : Measurable (fun φ : Sm => (φ : E3 → ℝ) x * (φ : E3 → ℝ) y) :=
      (ev_meas_at x).mul (ev_meas_at y)
    rw [integral_map hm.aemeasurable hxy.aestronglyMeasurable, hC]
    exact normalizedNzFull_covariance D P hL h180 i x y

end ConformalPhi4.Flow.FC
