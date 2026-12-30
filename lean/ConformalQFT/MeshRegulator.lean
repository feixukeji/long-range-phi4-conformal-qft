import ConformalQFT.MeshMoment
import ConformalPhi4.BMS.Regulator

/-! The large-field, fluctuation and joint regulator estimates use one
mesh energy bound, with the same threshold at all scales and depths. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set Filter Topology ProbabilityTheory ConformalPhi4 Flow Flow.FC BMS Tiling
open scoped ContDiff SchwartzMap FourierTransform Real ENNReal
open private GaussianSquare.transfer from ConformalPhi4.BMS.Regulator

attribute [local instance] BMS.regBlockMeas BMS.regBlockBorel BMS.regBlockCountable

variable {K : 𝓢(ℝ,ℝ)} {F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)

set_option maxHeartbeats 1400000 in
include hr hB hF in
theorem mesh_regulator {σ : ℕ} (hσ : 2 ≤ σ) (hu : σ ≤ 10) :
    ∃ κ₀ > (0:ℝ), ∀ s : ℝ, ∀ he : s ∈ Ioc (3/4:ℝ) (4/5), ∀ L : ℝ, ∀ hl : 1 ≤ L,
      ∀ k i : ℕ, ∀ X : Finset Blk, (∀ x ∈ X, x.lev = i) → ∀ κ ∈ Ioc 0 κ₀, ∀ κ' ∈ Ioc 0 κ,
      ∀ φ : BMS.Field σ hσ X,
      let P := noise hs hn he hl k
      let α := κ' * (L^(2*s))⁻¹
      let Z := restrictSmooth σ hσ X
      Integrable (fun ζ => largeReg κ (Z ζ + φ)) P ∧
      Integrable (fun ζ => fluctReg κ α (Z ζ)) P ∧
      Integrable (fun ζ => jointReg κ α (Z ζ) φ) P ∧
      (∫ ζ, largeReg κ (Z ζ + φ) ∂P) ≤ 2 ^ X.card * largeReg (2*κ) φ ∧
      (∫ ζ, fluctReg κ α (Z ζ) ∂P) ≤ 2 ^ X.card ∧
      (∫ ζ, jointReg κ α (Z ζ) φ ∂P) ≤ 2 ^ X.card * largeReg (3*κ) φ := by
  obtain ⟨κ₀, h₀, henergy⟩ := energy_bound hs hr hB hF hn hσ hu
  refine ⟨κ₀, h₀, ?_⟩
  intro s he L hl k i X hX κ hk κ' hk' φ P α Z
  let β := 3*κ * (L^(2*s))⁻¹
  have hk₀ := hk.1
  have hw : 0 ≤ (L^(2*s))⁻¹ := inv_nonneg.mpr (Real.rpow_nonneg (zero_le_one.trans hl) _)
  have hab : α ≤ β := mul_le_mul_of_nonneg_right (by linarith [hk'.2]) hw
  have hb₀ : 0 ≤ β := mul_nonneg (by positivity) hw
  obtain ⟨hi, hb⟩ := henergy s he L hl k i X hX κ hk
  have hz : Measurable Z := restrictSmooth_measurable σ hσ X
  have gm : Measurable (gradientEnergy (σ := σ) (hσ := hσ) (X := X)) :=
    GaussianSquare.grad_continuous.measurable
  have mm : Measurable (massEnergy (σ := σ) (hσ := hσ) (X := X)) :=
    GaussianSquare.mass_continuous.measurable
  have hg : Measurable (fun ζ => largeReg κ (Z ζ + φ)) :=
    ((gm.comp (hz.add_const φ)).const_mul κ).exp
  have hf : Measurable (fun ζ => fluctReg κ α (Z ζ)) :=
    ((gm.comp hz).const_mul κ).exp.mul ((mm.comp hz).const_mul α).exp
  have hj : Measurable (fun ζ => jointReg κ α (Z ζ) φ) :=
    (hg.mul_const (largeReg κ φ)).mul hf
  have hgrad (ζ : Sm) := mul_le_mul_of_nonneg_left (GaussianSquare.grad_add (Z ζ) φ) hk₀.le
  have hmass (ζ : Sm) := mul_le_mul_of_nonneg_right hab (GaussianSquare.mass_nonneg (Z ζ))
  have h₁ := GaussianSquare.transfer hi hb (c := largeReg (2*κ) φ) (Real.exp_pos _).le hg
    (fun _ => (Real.exp_pos _).le) (fun ζ => by
      change largeReg κ (Z ζ + φ) ≤ fluctReg (3*κ) β (Z ζ) * largeReg (2*κ) φ
      simp only [fluctReg, largeReg, ← Real.exp_add, Real.exp_le_exp]
      linarith only [hgrad ζ, mul_nonneg hb₀ (GaussianSquare.mass_nonneg (Z ζ)),
        mul_nonneg hk₀.le (GaussianSquare.grad_nonneg (Z ζ))])
  have h₂ := GaussianSquare.transfer hi hb zero_le_one hf
    (fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (fun ζ => by
      change fluctReg κ α (Z ζ) ≤ fluctReg (3*κ) β (Z ζ) * 1
      simp only [fluctReg, largeReg, mul_one, ← Real.exp_add, Real.exp_le_exp]
      exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (GaussianSquare.grad_nonneg _))
        (hmass ζ))
  have h₃ := GaussianSquare.transfer hi hb (c := largeReg (3*κ) φ) (Real.exp_pos _).le hj
    (fun _ => by unfold jointReg fluctReg largeReg; positivity) (fun ζ => by
      change jointReg κ α (Z ζ) φ ≤ fluctReg (3*κ) β (Z ζ) * largeReg (3*κ) φ
      simp only [jointReg, fluctReg, largeReg, ← Real.exp_add, Real.exp_le_exp]
      linarith only [hgrad ζ, hmass ζ])
  exact ⟨h₁.1, h₂.1, h₃.1, h₁.2, h₂.2.trans_eq (mul_one _), h₃.2⟩

end ConformalQFT.Lattice.Mesh
