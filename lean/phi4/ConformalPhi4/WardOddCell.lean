import ConformalPhi4.WardOddAverage

/-! On the support of the bare source the covariance smeared
against the source loses all periodic images in a large cell. -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume
open Ward1 (BC Gf Jf KK XX V1 v1)
set_option maxHeartbeats 1500000
variable {D : DCutoff} {Δ g μ c : ℝ} {L n m q M : ℕ}
  {C : Sm} {j χ : E3 → ℝ} {γ : Measure Sm} {f : Test}

def openCov (D : DCutoff) (Δ : ℝ) (s : ℝ) (j : E3 → ℝ) (y : E3) :=
  ∫ x, j x * D.P Δ s 1 (euclid (y-x))

theorem cell_cov [IsProbabilityMeasure γ] (hL : 1 ≤ L) (hd : 1 ≤ 2*Δ) (hq : 1 ≤ q)
    (hC : ∀ z, (C : E3 → ℝ) z = ∑' k : DCutoff.Grid,
      D.P Δ ((L:ℝ)^M)⁻¹ 1 (euclid z + shift (side L M q) k))
    (h : Ward1.GF γ id C) (hj : ∀ x, j x ≠ 0 → ‖x‖ ≤ side L M q/8) (y : E3) :
    cellWeight (side L M q) y * sourceCov j C y = openCov D Δ ((L:ℝ)^M)⁻¹ j y := by
  let p := side L M q
  let s := ((L:ℝ)^M)⁻¹
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have hs : 0 ≤ s := by unfold s; positivity
  have ht : s ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hl)
  have hp : 0 < p := side_positive hL M q
  have hr : 1 ≤ s * (p/4) := by
    have hh : 0 < (L:ℝ)^M := by positivity
    rw [show s * (p/4) = ((q:ℝ)+3)/4 by unfold p s side; field_simp]
    linarith [show (1:ℝ) ≤ q by exact_mod_cast hq]
  rw [sourceCov,openCov,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  by_cases hx : j x = 0
  · simp [hx]
  have hx' : ‖x‖ ≤ p/8 := hj x hx
  by_cases hy : cellWeight p y = 0
  · have h₁ : p/2 ≤ ‖y‖ := le_of_not_gt fun hh => by
      rw [cell_small hh] at hy; exact one_ne_zero hy
    have h₂ := window_far D hd hs ht hr (z := y-x) (by linarith [norm_sub_norm_le y x])
    have h₃ := h₂.eq_of_nhds
    rw [D.shell_value hd hs ht] at h₃
    change cellWeight p y * _ = _ * D.P Δ s 1 _
    rw [hy,zero_mul]
    exact (congrArg (j x * ·) h₃).trans (mul_zero _) |>.symm
  have hy₁ : cellWeight p y = 1 := by unfold cellWeight at hy ⊢; split <;> simp_all
  have hz : ‖y-x‖ < 3*p/4 := by linarith [cell_large hy,norm_sub_le y x]
  have he := (window_cov D hd hs ht hC hr hz).eq_of_nhds
  rw [D.shell_value hd hs ht] at he
  change cellWeight p y * _ = _
  rw [hy₁,one_mul,← h.even (x-y),neg_sub,he]
  rfl

theorem odd_finite (hL : 1 ≤ L) (hd : 1 ≤ 2*Δ) (hg : 0 < g)
    (law : D.Gaussian Δ L M q γ) (hq : 1 ≤ q)
    (hj : BC j) (hc : Continuous j) (hb : ∀ x, j x ≠ 0 → ‖x‖ ≤ side L M q/8) (μ : ℝ) :
    let w := gibbs D Δ g μ (side L M q) j
    let H := openCov D Δ ((L:ℝ)^M)⁻¹ j
    avg γ w (BMS.FluctuationLaw.smearSource j) = (∫ y, j y * H y) -
      ∫ y, H y * avg γ w (fun φ : Sm => v1 g μ (D.P Δ 0 1 0) ((φ : E3 → ℝ) y)) := by
  intro w H
  have := law.1
  obtain ⟨C,hC,h⟩ := gaussian_GF hL hd law
  have hp := side_positive hL M q
  have hz : 0 < ∫ φ, w φ ∂γ := integral_exp_pos (gibbs_integrable hL hg law μ _ hj)
  have he := funext (Gf_cell D Δ g μ (side L M q) j)
  have hz' := hz.ne'
  unfold w at hz'
  rw [← he] at hz'
  have e := ibp_integrated h hj hc (cellWeight_bc hp) (cellWeight_nonneg _) hg hz'
  rw [he] at e
  have heq := cell_cov hL hd hq hC h hb
  have h₁ : (∫ x, j x * sourceCov j C x) = ∫ x, j x * H x := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only [H]
    by_cases hx : j x = 0
    · simp [hx]
    rw [← heq,cell_small (by linarith [hb x hx] : ‖x‖ < side L M q/2),one_mul]
  simp only [heq,h₁] at e
  exact e

end
end ConformalPhi4.Limit
