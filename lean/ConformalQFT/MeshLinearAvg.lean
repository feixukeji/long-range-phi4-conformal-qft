import ConformalQFT.MeshProjection
import ConformalPhi4.BMS.LinearFine

/-! Averaging the linear remainder against mesh noise preserves parity.
The field and zero-field estimates share a threshold chosen before the
blocking factor and the mesh depth. -/

namespace ConformalQFT.Lattice.Mesh.Linear
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical BMS.Order.Linear
open scoped ENNReal SchwartzMap Real FourierTransform
open private BMS.Order.Linear.translate from ConformalPhi4.BMS.LinearFine

variable {K : 𝓢(ℝ,ℝ)} {F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)

theorem noise_neg {s L : ℝ} (he : s ∈ Ioc (3/4:ℝ) (4/5)) (hl : 1 ≤ L) (k : ℕ) :
    (noise hs hn he hl k).map (fun ζ => -ζ) = noise hs hn he hl k := by
  let P := noise hs hn he hl k
  have hm : Measurable (fun ζ : Sm => -ζ) := measurable_neg
  have hg := noise_gaussian_values hs hn he hl k
  have hz (x : E3) : (∫ ζ : Sm, (ζ : E3 → ℝ) x ∂P) = 0 := by
    simpa only [pa_zero] using noise_mean hs hn he hl k 0 x
  have hmap : ProbabilityTheory.IsGaussianProcess (fun (x : E3) (φ : Sm) => (φ : E3 → ℝ) x)
      (P.map (fun ζ => -ζ)) := by
    refine ⟨fun I => ⟨?_⟩⟩
    have hev : Measurable (fun φ : Sm => I.restrict (φ : E3 → ℝ)) :=
      measurable_pi_lambda _ fun x => ev_meas_at x
    rw [Measure.map_map hev hm]
    have h := ((hg.smul (fun _ => -1)).hasGaussianLaw I).isGaussian_map
    simp only [neg_one_smul] at h
    exact h
  refine centeredGaussianSm_ext hmap hg (fun x => ?_) hz (fun x y => ?_)
  · rw [integral_map hm.aemeasurable (ev_meas_at x).aestronglyMeasurable]
    change (∫ ζ, -(ζ : E3 → ℝ) x ∂P) = 0
    rw [integral_neg, hz, neg_zero]
  · have hxy : Measurable (fun φ : Sm => (φ : E3 → ℝ) x * (φ : E3 → ℝ) y) :=
      (ev_meas_at x).mul (ev_meas_at y)
    rw [integral_map hm.aemeasurable hxy.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun ζ => neg_mul_neg _ _)

set_option maxHeartbeats 1400000 in
include hr hB hF in
theorem avg {σ : ℕ} {hσ : 2 ≤ σ} (n : ℕ) (hs' : 4 ≤ σ) (hu : σ ≤ 10) :
    ∃ κ₀ > (0:ℝ), ∀ κ ∈ Ioc 0 κ₀, ∀ κ' ∈ Ioc 0 κ, ∃ T > (0:ℝ),
    ∀ {L : ℕ} (hl : 1 ≤ L) {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/5)) (k : ℕ) {h : ℝ}, 0 < h →
    ∀ {X : Finset Blk}, IsPoly L 0 X → ∀ R : BMS.Field σ hσ X → ℂ,
    BMS.Order.StepReg.Reg n R → (∀ φ, R (-φ) = R φ) →
    BMS.Order.fieldNorm n h κ R ≠ ⊤ → BMS.Order.zeroFieldNorm n (referenceRadius L ε) R ≠ ⊤ →
    let P := noise hs hn (power_interval he) (by exact_mod_cast hl : (1:ℝ) ≤ L) k
    let t := referenceRadius L ε
    AvgBounds n h t κ (mean P R) (fineFee n T * 2^X.card * BMS.Order.fieldNorm n h κ R)
      (fineFee n T * 2^X.card * star n h t κ R) ∧ ∀ ψ, mean P R (-ψ) = mean P R ψ := by
  obtain ⟨τ, hτ, ht⟩ := taylor_fluctuation hs hr hB hF hn n σ hs' hu
  obtain ⟨ρ, hρ, hreg⟩ := mesh_regulator hs hr hB hF hn hσ hu
  refine ⟨min τ (ρ/2), lt_min hτ (by positivity), ?_⟩
  intro κ hk κ' hk'
  obtain ⟨hκτ, hκρ⟩ := le_min_iff.mp hk.2
  have hκ := hk.1
  obtain ⟨T, hT, htaylor⟩ := ht κ ⟨hκ, hκτ⟩ κ' hk'
  refine ⟨T, hT, ?_⟩
  intro L hl ε he k h hh X hx R hR
  obtain ⟨A, rfl⟩ := hR
  intro heven hf hz P t
  have hL : (1:ℝ) ≤ L := by exact_mod_cast hl
  have hstar : star n h t κ A ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hz, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf⟩
  obtain ⟨_, hd, _, hzero⟩ := htaylor L ε hl he k 0 X hx A h hh hstar
  have hc : fineFee n T * 2^X.card ≠ ⊤ :=
    ENNReal.mul_ne_top fineFee_fin (by finiteness)
  have hfee : fineFee n T = (n+1:ℝ≥0∞) + ENNReal.ofReal T := by
    rw [fineFee, ENNReal.ofReal_add (by positivity) hT.le,
      ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  refine ⟨⟨hd, ENNReal.mul_ne_top hc hf, ENNReal.mul_ne_top hc hstar, ?_, hzero.trans ?_⟩, ?_⟩
  · intro φ
    have hX := hreg _ (power_interval he) L hL k 0 X hx.2
    have hφ := hX κ ⟨hκ, by linarith⟩ κ' hk' φ
    have hi : Integrable (fun ζ => largeReg (2*κ) (restrictSmooth σ hσ X ζ)) P := by
      simpa only [add_zero] using (hX (2*κ) ⟨by positivity, by linarith⟩
        κ' ⟨hk'.1, by linarith [hk'.2]⟩ (0 : BMS.Field σ hσ X)).1
    refine (BMS.Order.Linear.translate A (trace_bound_uniform hs') hh hκ hf hi φ
      hφ.1 hφ.2.2.2.1).trans ?_
    rw [hfee, mul_left_comm (BMS.Order.fieldNorm ..), ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right le_self_add zero_le) zero_le) zero_le
  · rw [hfee, ENNReal.ofReal_mul hT.le, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le_add_self zero_le) zero_le
  · intro ψ
    have hflip : P.map (fun ζ => -ζ) = P := noise_neg hs hn (power_interval he) hL k
    have hchange := integral_map_equiv (μ := P) (MeasurableEquiv.neg Sm)
      (fun ζ => A (restrictSmooth σ hσ X ζ + -ψ))
    change (∫ ζ, A (restrictSmooth σ hσ X ζ + -ψ) ∂P.map (fun ζ => -ζ)) =
      ∫ ζ, A (restrictSmooth σ hσ X (-ζ) + -ψ) ∂P at hchange
    rw [hflip] at hchange
    unfold mean averagedR
    rw [hchange]
    simp only [map_neg, ← neg_add, heven]

end ConformalQFT.Lattice.Mesh.Linear
