import ConformalQFT.TwistRootLift

/-! Simultaneous bounds for the actual covariance, the transported
kernel and the moving comparison box. All constants in this module are
chosen before the volume and the depth. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open scoped SchwartzMap Real FourierTransform ENNReal
open private Moving.quartic_width from ConformalQFT.MovingEstimate
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500
attribute [local irreducible] System.run Shell.covariance Shell.fluctuation

variable {S : System} {g m A H G κ c ε : ℝ} {k L : ℕ}

abbrev inStage (S : System) (g m : ℝ) (k : ℕ) (A : ℝ) :=
  Contour.InBox 10 S.L k A S.κ S.ε S.c (S.stage g k).x ηB (S.run g m k)

abbrev scales (S : System) (g : ℝ) (k : ℕ) (A : ℝ) :=
  Contour.Scales 10 S.L A A S.ε S.c (S.stage g k).x

lemma reference_le (h : scales S g k A) : (S.stage g k).t ≤ (S.stage g k).h := by
  have ht := (BMS.Order.reference_bounds S.odd.pos h.ep).1
  refine (div_le_one h.hp).mp ?_
  exact (pow_le_one_iff_of_nonneg (div_nonneg ht.le h.hp.le) (by decide : 10 ≠ 0)).mp
    (h.ratio.trans (pow_le_one₀ h.dp.le h.2.2.1.2))

lemma couplings (h : scales S g k A) (hu : inStage S g m k A)
    (hc : ∀ j, CovBound (S.L^j) A (C S j)) :
    BMS.Order.Interpolation.Couplings A A (S.stage g k).x (C S k 0) (b S k)
      (S.run g m k).g (S.run g m k).m := by
  have hd : d S = scalingDimension S.ε := Contour.dimension _
  have h₀ (j) : |Contour.cov S.F S.ε S.L j 0| ≤ A := by
    rw [Contour.cov,← hd]
    exact (hc j 0).1
  have h' := h.couples S.odd.pos hu.1 (h₀ k) (h₀ (k+1))
  unfold b C
  rw [hd]
  exact h'

lemma make_scales (hc : 0 < c) (ha : c ≤ BMS.Order.Stability.cap 10 A) (ho : Odd L) :
    ∃ x₀ > (0:ℝ), ∀ x ∈ Ioc 0 x₀, ∀ ε ∈ Ioc (0:ℝ) (1/5), (L:ℝ)^ε ≤ 4/3 →
      Contour.Scales 10 L A A ε c x := by
  obtain ⟨x₀,hx₀,h⟩ := Contour.choose_threshold (by decide : 9 ≤ 10) ho.pos (A := A) (J := A) hc
  refine ⟨x₀,hx₀,fun x hx ε he hL => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := h x hx ε he c le_rfl
  exact ⟨he,hL.trans (by norm_num),⟨hx.1,h₁⟩,hc,ha,h₂,h₃,h₄⟩

theorem domain {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1) (hH : 1 ≤ H) :
    ∃ A ≥ (1:ℝ), ∃ x₀ > (0:ℝ), ∀ {L : ℕ} (ho : Odd L) {ε : ℝ}
      (he : ε ∈ Ioc (0:ℝ) (1/5)) (κ c : ℝ),
      let S := actual hs hn ho he κ c
      (∀ j, CovBound (S.L^j) A (C S j)) ∧
      ∀ G ∈ Ioc 0 x₀, ∀ g m, S.Tuned g m → ∀ k,
        (S.stage g k).Range G → (S.stage g k).e ≤ H*(S.stage g k).x → inStage S g m k A := by
  obtain ⟨J,hJ,hker⟩ := uniform_control hB hF hn
  let A := max 1 (max J (2*H^3))
  have hj : J ≤ A := (le_max_left ..).trans (le_max_right ..)
  have ha : 2*H^3 ≤ A := (le_max_right ..).trans (le_max_right ..)
  obtain ⟨x₀,hx₀,hw⟩ := Moving.quartic_width hH
  refine ⟨A,le_max_left ..,min 1 x₀,lt_min one_pos hx₀,?_⟩
  intro L ho ε he κ c S
  have hb (k) := hker _ (power_interval he) L ho.pos k
  refine ⟨fun j z => ⟨((hb j).2.2.1 z).1.trans hj,
    ((hb j).2.2.1 z).2.trans (mul_le_mul_of_nonneg_right hj (sq_nonneg _))⟩,?_⟩
  intro G hG g m hu k hr hhi
  have hx := hr.2.2.2.2.2.2.2
  have h := hx.2.le.trans hG.2
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp h
  exact Stage.ball_in_box hH ha ⟨hx.1,h₁⟩ hr.epos hhi (hw _ ⟨hx.1,h₂⟩ _ hr.epos hhi)
    (Contour.kernel_mono (hb k).2.1 hj) ((hu k).2.1.mono hr.epos (by norm_num))

end
end ConformalQFT.Lattice.Mesh.Quotient
