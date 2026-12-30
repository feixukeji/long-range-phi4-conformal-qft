import ConformalQFT.MeshRegulator
import ConformalQFT.MeshCenters
import ConformalPhi4.BMS.TaylorFluctuation

/-! Taylor estimates for averaging an activity against the mesh fluctuation.
The doubled regulator controls differentiation under the integral, and the
fluctuation regulator controls the jet at zero. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set Filter Topology ProbabilityTheory ConformalPhi4 Flow Flow.FC BMS Tiling
open scoped ENNReal ContDiff SchwartzMap Real FourierTransform

private lemma strength_eq (L : ℕ) (ε κ' : ℝ) :
    fluctuationStrength L ε κ' = κ' * ((L:ℝ)^(2 * power ε))⁻¹ := by
  rw [fluctuationStrength, show -(3+ε)/2 = -(2 * power ε) by unfold power; ring,
    Real.rpow_neg (Nat.cast_nonneg _)]

variable {K : 𝓢(ℝ,ℝ)} {F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)

set_option maxHeartbeats 1400000 in
include hr hB hF in
theorem taylor_fluctuation (n σ : ℕ) (hσ : 4 ≤ σ) (hu : σ ≤ 10) :
    ∃ κ₀ > (0:ℝ), ∀ κ ∈ Ioc 0 κ₀, ∀ κ' ∈ Ioc 0 κ, ∃ A > (0:ℝ),
    ∀ (L : ℕ) (ε : ℝ) (hL : 1 ≤ L) (he : ε ∈ Ioc (0:ℝ) (1/5)) (k i : ℕ) (X : Finset Blk),
    IsPoly L i X → ∀ (R : BMS.Order.Activity n σ ((by decide : 2 ≤ 4).trans hσ) X) (h : ℝ), 0 < h →
    let p := (by decide : 2 ≤ 4).trans hσ
    let P := noise hs hn (power_interval he) (by exact_mod_cast hL : (1:ℝ) ≤ L) k
    let r := referenceRadius L ε
    let S := BMS.Order.zeroFieldNorm n r R + ENNReal.ofReal ((r/h)^n) * BMS.Order.fieldNorm n h κ R
    S ≠ ⊤ → (∀ φ : BMS.Field σ p X, Integrable (fun ζ => R (restrictSmooth σ p X ζ + φ)) P) ∧
      ContDiff ℝ n (fun φ : BMS.Field σ p X => ∫ ζ, R (restrictSmooth σ p X ζ + φ) ∂P) ∧
      (∀ ζ, BMS.Order.fieldJet n r R ζ ≤ ENNReal.ofReal (A * fluctReg κ (fluctuationStrength L ε κ') ζ) * S) ∧
      BMS.Order.zeroFieldNorm n r (fun φ : BMS.Field σ p X => ∫ ζ, R (restrictSmooth σ p X ζ + φ) ∂P) ≤
        ENNReal.ofReal (A * 2^X.card) * S := by
  obtain ⟨ρ, hρ, hreg⟩ := mesh_regulator hs hr hB hF hn ((by decide : 2 ≤ 4).trans hσ) hu
  refine ⟨ρ/2, by positivity, ?_⟩
  intro κ hk κ' hk'
  obtain ⟨C, hC, ht⟩ := BMS.Order.taylor_fluctuation_pointwise n σ hσ hk.1 hk'
  let A := ((n:ℝ)+1) * C
  have hA : 0 < A := by unfold A; positivity
  have hCA : C ≤ A := le_mul_of_one_le_left hC.le (by simp)
  refine ⟨A, hA, ?_⟩
  intro L ε hL he k i X hx R h hh p P r S hS
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hr₀ : 0 < r := Real.rpow_pos_of_pos (zero_lt_one.trans_le hl) _
  have hf : BMS.Order.fieldNorm n h κ R ≠ ⊤ := by
    intro htop
    have hp : ENNReal.ofReal ((r/h)^n) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    apply hS
    unfold S
    rw [htop, ENNReal.mul_top hp, add_top]
  let Z := restrictSmooth σ p X
  let α := fluctuationStrength L ε κ'
  have hk₀ := hk.1
  have H := hreg _ (power_interval he) L hl k i X hx.2 κ ⟨hk₀, by linarith [hk.2]⟩
    κ' hk' (0 : BMS.Field σ p X)
  have H₂ := hreg _ (power_interval he) L hl k i X hx.2 (2*κ) ⟨by positivity, by linarith [hk.2]⟩
    κ' ⟨hk'.1, by linarith [hk'.2]⟩ (0 : BMS.Field σ p X)
  have hi : Integrable (fun ζ => largeReg (2*κ) (Z ζ)) P := by
    simpa only [add_zero] using H₂.1
  have hfl : Integrable (fun ζ => fluctReg κ α (Z ζ)) P ∧
      (∫ ζ, fluctReg κ α (Z ζ) ∂P) ≤ 2^X.card := by
    unfold α
    rw [strength_eq]
    exact ⟨H.2.1, H.2.2.2.2.1⟩
  have hp := ht hL he.1 R hh hS
  let b (ζ : Sm) := C * fluctReg κ α (Z ζ) * S.toReal
  have hb : Integrable b P := (hfl.1.const_mul C).mul_const _
  have hpos (ζ) : 0 < C * fluctReg κ α (Z ζ) :=
    mul_pos hC (mul_pos (Real.exp_pos _) (Real.exp_pos _))
  have hb₀ (ζ) : 0 ≤ b ζ := mul_nonneg (hpos ζ).le ENNReal.toReal_nonneg
  have hjet (ζ) : BMS.Order.fieldJet n r R (Z ζ) ≤ ENNReal.ofReal (b ζ) := by
    unfold b
    rw [ENNReal.ofReal_mul (hpos ζ).le, ENNReal.ofReal_toReal hS]
    exact hp _
  have : IsProbabilityMeasure P := by unfold P; infer_instance
  obtain ⟨hI, hd, havg⟩ := BMS.Order.average_jet R (trace_bound_uniform hσ) h r κ hh hr₀ hk₀
    hf hi b hb hjet hb₀
  refine ⟨hI, hd, fun ζ => (hp ζ).trans ?_, havg.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hCA (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le)) zero_le
  · rw [← ENNReal.ofReal_toReal hS, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold b
    rw [integral_mul_const, integral_const_mul, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfl.2 hA.le) ENNReal.toReal_nonneg

end ConformalQFT.Lattice.Mesh
