import ConformalQFT.MeshLineControl
import ConformalQFT.MeshRadii

/-! A common dominating function at the physical parameter for each
occupation on an entire set of input coordinates. -/
namespace ConformalQFT.Lattice.Mesh.Contour
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open BMS.Order.Interpolation BMS.Order.Line BMS.Order.Stability
open scoped ENNReal SchwartzMap Real FourierTransform
open private strength_eq from ConformalQFT.MeshAverage
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500

variable {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    {n σ : ℕ} {hσ : 2 ≤ σ} {A : ℝ}

include hr hB hF in
theorem line_domain (hn' : 9 ≤ n) (hσ' : 4 ≤ σ) (hu : σ ≤ 10) (hA : 0 < A) :
    ∃ κ₀ > (0:ℝ), ∀ κ ∈ Ioc 0 κ₀, ∃ c₀ > (0:ℝ), ∀ cmin > (0:ℝ),
    ∀ L : ℕ, ∀ ho : Odd L, ∃ d₀ > (0:ℝ), ∀ {ε d c η : ℝ}, c ∈ Icc cmin c₀ →
    ∀ he : ε ∈ Ioc (0:ℝ) (1/5), (L:ℝ)^ε ≤ 2 → d ∈ Ioc 0 d₀ →
    ∀ (k : ℕ) (u v : Input σ hσ) {U : Set ℂ}, (∀ z ∈ U, InBox n L k A κ ε c d η (u.line v z)) →
    let P := noise hs hn (power_interval he) (by exact_mod_cast ho.pos : (1:ℝ) ≤ L) k
    let α := fluctuationStrength L ε κ
    let Δ := scalingDimension ε
    let C := cov F ε L k
    let b := ct F ε L k
    (∀ Y : Finset Blk, (∀ x ∈ Y, x.lev = 0) →
      Integrable (fun ζ => fluctReg (3*κ) α (restrictSmooth σ hσ Y ζ)) P) ∧
    ∀ Z, IsPoly L 1 Z → ∀ φ : BMS.Field σ hσ Z,
    (∀ X, Controlled U σ hσ X κ α (fun y => Step.factorK (L^k) ho Δ C b (u.line v y) φ 1 X)) ∧
    ∀ x, Controlled U σ hσ {x} κ α (fun y =>
      Step.factorP (L^k) ho Δ (u.line v y).g (u.line v y).m (C 0) b φ 1 x) := by
  obtain ⟨ν,hν,hrg⟩ := mesh_regulator hs hr hB hF hn hσ hu
  obtain ⟨J,hJ,hAJ,hcov⟩ := cov_control hB hF hn A
  refine ⟨ν/3,by positivity,fun κ hk => ⟨cap n J,(cap_bounds n J).1,?_⟩⟩
  intro cmin hmin L ho
  obtain ⟨d₀,hd₀,hth⟩ := choose_threshold (A := A) (J := J) hn' ho.pos hmin
  obtain ⟨D,hD,hin⟩ := domain_input (hσ := hσ) (n := n) (by omega) hσ' ho.pos hJ hAJ hA hk.1
    ⟨hk.1,le_rfl⟩
  refine ⟨d₀,hd₀,?_⟩
  intro ε d c η hc he hLe hd k u v U hbox P α Δ C b
  obtain ⟨hd',hcap,hm,hratio,_⟩ := hth d hd ε he c hc.1
  have H : Scales n L A J ε c d :=
    ⟨he,hLe,⟨hd.1,hd'⟩,hmin.trans_le hc.1,hc.2,hcap,hm,hratio⟩
  have hl : (1:ℝ) ≤ L := by exact_mod_cast ho.pos
  have hk' := hk.1
  have hC := hcov ho.pos he k
  have hb := (hcov ho.pos he (k+1) 0).1
  obtain ⟨r,hr₁⟩ := fits_any false hd.1 η 1
  have hr' := hr₁.pos
  refine ⟨fun Y hy => ?_,fun Z hZ φ => line_control (n := n) ho hk.1 H.hp hZ φ u v
    (by unfold powers; positivity : 0 ≤ D * powers r) ?_ ?_⟩
  · rw [show α = _ from strength_eq L ε κ]
    exact (hrg _ (power_interval he) L hl k 0 Y hy (3*κ) ⟨by positivity,by linarith [hk.2]⟩
      κ ⟨hk',by linarith⟩ 0).2.1
  · intro y hy z
    obtain ⟨r',hfit⟩ := fits_any false hd.1 η z
    have hsum := hin H hC hb ho _ (hbox y hy) hfit
    exact Contour.build ho.pow hσ' ho.pos hJ (kernel_mono (hbox y hy).2.1 hAJ) hC
      (hbox y hy).2.2.1 (hbox y hy).2.2.2.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum)
  · exact fun y hy => hin H hC hb ho _ (hbox y hy) hr₁

end
end ConformalQFT.Lattice.Mesh.Contour
