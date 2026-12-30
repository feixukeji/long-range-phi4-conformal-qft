import ConformalPhi4.Point.Cutoff

/-! 每个环带移回固定球。六阶喷射、体积因子和几何权共花十次幂，
由高阶 Schwartz 衰减吸收。 -/
open MeasureTheory Filter Topology
open scoped SchwartzMap
namespace ConformalPhi4.Point
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Limit
open Abstract (scale lap)
open SchwartzSep (P)
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {ν : Law} {Δ : ℝ}

def band (j : ℕ) (f : Test) := trunc (j+1) f - trunc j f
def amplified (j : ℕ) (f : Test) := (4 * rad j) • band j f
def movedBand (Δ : ℝ) (j : ℕ) (f : Test) :=
  scale Δ (Real.log (rad j)⁻¹) (amplified j f)

lemma band_cs (j : ℕ) (f : Test) : HasCompactSupport (amplified j f) :=
  HasCompactSupport.smul_left (f := fun _ => 4 * rad j)
    ((trunc_cs (j+1) f).sub (trunc_cs j f))

lemma band_radius (j : ℕ) (f : Test) {x : R3} (hx : 4 * rad j < ‖x‖) : band j f x = 0 := by
  have h := rad_pos j
  have h₁ : trunc (j+1) f x = 0 := by
    by_contra hn
    have hb := trunc_support _ _ hn
    rw [rad_succ] at hb
    linarith
  have h₂ : trunc j f x = 0 := by
    by_contra hn
    linarith [trunc_support _ _ hn]
  simp [band,h₁,h₂]

lemma band_error (f : Test) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ j, P R3 16 (band j f) ≤ B / rad j ^ 10 := by
  obtain ⟨B,hB,h⟩ := trunc_error f 16 10
  refine ⟨B+B,by positivity,fun j => ?_⟩
  rw [show band j f = (f - trunc j f) - (f - trunc (j+1) f) by unfold band; abel,add_div]
  refine (map_sub_le_add _ _ _).trans (add_le_add (h j) ((h (j+1)).trans ?_))
  have hr := rad_pos j
  rw [rad_succ]
  gcongr
  linarith

lemma raw_moved (Δ : ℝ) (j : ℕ) (f : Test) :
    raw (movedBand Δ j f) = scl (rad j ^ (3-Δ) * (4 * rad j)) (rad j) (raw (band j f)) := by
  rw [movedBand,raw_scale,Real.exp_log (inv_pos.mpr (rad_pos j)),inv_inv,
    Real.inv_rpow (rad_pos j).le,← Real.rpow_neg (rad_pos j).le,neg_sub]
  ext x
  simp only [scl_apply]
  change _ * (4 * rad j * _) = _ * _
  rw [← mul_assoc]
  rfl

lemma movedBound (hd : 0 ≤ Δ) (f : Test) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ j, BoundedTest 4 M (movedBand Δ j f) := by
  obtain ⟨B,hB,hb⟩ := band_error f
  refine ⟨4 * (2^16 * B),by positivity,fun j => ?_⟩
  have hr := rad_pos j
  refine ⟨closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall,by positivity,fun a ha x => ?_⟩
  · rw [Metric.mem_closedBall,dist_zero_right]
    by_contra! hn
    have ho : 4 * rad j < ‖rad j • x‖ := by
      rw [norm_smul,Real.norm_of_nonneg hr.le,mul_comm]
      gcongr
    apply hx
    simp only [movedBand,Abstract.scale_apply,Real.exp_log (inv_pos.mpr hr),inv_inv,
      amplified,smul_apply,smul_eq_mul,band_radius j f ho,mul_zero]
  let k := a 0 + a 1 + a 2
  have hk : k ≤ 6 := (Finset.mem_filter.mp ha).2
  have hl : (wd a).length ≤ 16 := by
    simp only [wd,List.length_append,List.length_replicate]
    unfold k at hk
    omega
  have hw (y : E3) : wt4 y ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (norm_nonneg _)) (by norm_num)
  have hu := raw_weighted (band j f) (wd a) hl (rad j • x)
  have hd' : rad j ^ (3-Δ) ≤ rad j ^ 3 := by
    exact (Real.rpow_le_rpow_of_exponent_le (rad_ge _) (show 3-Δ ≤ (3:ℝ) by linarith)).trans_eq
      (by rw [Real.rpow_ofNat])
  have hp := apply_nonneg (P R3 16) (band j f)
  rw [raw_moved,pa_scl,scl_apply,pa_wd,abs_mul,abs_of_nonneg (by positivity :
    0 ≤ rad j ^ (3-Δ) * (4 * rad j) * rad j ^ k)]
  calc
    _ ≤ (rad j ^ 3 * (4 * rad j) * rad j ^ 6) * (2^16 * (B / rad j ^ 10)) := by
      refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hd' (by positivity))
        (pow_le_pow_right₀ (rad_ge j) hk) (by positivity) (by positivity))
        (hu.trans ?_) (abs_nonneg _) (by positivity)
      exact (mul_le_of_le_one_right (by positivity) (hw _)).trans
        (mul_le_mul_of_nonneg_left (hb j) (by positivity))
    _ = _ := by field_simp

theorem lap_scale (hs : DScale Δ ν) (t : ℝ) (f : Test) : lap ν (scale Δ t f) = lap ν f := by
  let a := fun _ : Fin 1 => scale Δ t f
  let b := fun _ : Fin 1 => f
  let F := fun y : Fin 1 → ℝ => Real.exp (y 0)
  have hm : Measurable F := (measurable_pi_apply 0).exp
  have hh (u : Fin 1 → Test) :
      (∫ y, F y ∂ν.map (fun φ i => φ (u i))) = lap ν (u 0) := by
    have h : Measurable (fun (φ : Field R3) i => φ (u i)) :=
      measurable_pi_lambda _ fun i => (FieldBorel.cont_ev (u i)).measurable
    rw [integral_map h.aemeasurable hm.aestronglyMeasurable]
    rfl
  exact (hh a).symm.trans ((congrArg (fun v => ∫ y, F y ∂v)
    (hs _ (Real.exp_pos t) 1 b a (fun _ _ => rfl))).trans (hh b))

theorem lap_amplified (hd : 0 ≤ Δ) (hs : DScale Δ ν) (hb : LapBound ν) (f : Test) :
    ∃ B : ℝ, ∀ j, lap ν (amplified j f) ≤ B := by
  obtain ⟨M,hM,hm⟩ := movedBound hd f
  obtain ⟨B,h⟩ := hb 4 M hM
  exact ⟨B,fun j => (lap_scale hs (Real.log (rad j)⁻¹) (amplified j f)).symm.le.trans
    (h _ (hm j)).2⟩

end
end ConformalPhi4.Point
