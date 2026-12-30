import ConformalPhi4.BMS.TaylorField
import ConformalPhi4.BMS.TaylorAverage

/-! 附录 A：以同一个常数控制涨落平移的喷射和高斯平均的零场喷射。 -/
open MeasureTheory
open scoped ENNReal
namespace ConformalPhi4.BMS.Order
open Flow Flow.FC Tiling GaussianSquare
noncomputable section
set_option maxHeartbeats 1000000

theorem taylor_fluctuation_uniform (n σ : ℕ) (hs : 4 ≤ σ) {K₁ κ κ' : ℝ}
    (h₁ : 0 < K₁) (hk : 0 < κ) (hk₂ : 2*κ ≤ budget K₁ σ) (hk' : κ' ∈ Set.Ioc 0 κ) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ {L : ℕ} {ε : ℝ}, 1 ≤ L → 0 < ε →
    ∀ {D : CovarianceData K₁ σ L ε} (M : FluctuationLaw D) {i : ℕ} {X : Finset Blk},
      IsPoly L i X → ∀ (K : Activity n σ ((by decide : 2 ≤ 4).trans hs) X)
      {h : ℝ}, 0 < h →
      let hσ := (by decide : 2 ≤ 4).trans hs
      let hstar := referenceRadius L ε
      let size := zeroFieldNorm n hstar K + ENNReal.ofReal ((hstar / h)^n) * fieldNorm n h κ K
      size ≠ ⊤ →
        (∀ φ : Field σ hσ X, Integrable (fun ζ => K (restrictSmooth σ hσ X ζ + φ)) M.P) ∧
        ContDiff ℝ n (fun φ : Field σ hσ X => ∫ ζ, K (restrictSmooth σ hσ X ζ + φ) ∂M.P) ∧
        (∀ ζ, fieldJet n hstar K ζ ≤
          ENNReal.ofReal (K₀ * fluctReg κ (fluctuationStrength L ε κ') ζ) * size) ∧
        zeroFieldNorm n hstar (fun φ : Field σ hσ X => ∫ ζ, K (restrictSmooth σ hσ X ζ + φ) ∂M.P) ≤
          ENNReal.ofReal (K₀ * 2 ^ X.card) * size := by
  obtain ⟨A,hA,ht⟩ := taylor_fluctuation_pointwise n σ hs hk hk'
  let B := ((n:ℝ)+1)*A
  have hB : 0 < B := by unfold B; positivity
  have hab : A ≤ B := le_mul_of_one_le_left hA.le (by simp)
  refine ⟨B,hB,?_⟩
  intro L ε hL he D M i X hx K h hh hσ r S hS
  have := M.probability
  let Z := restrictSmooth σ hσ X
  let α := fluctuationStrength L ε κ'
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  have hr : 0 < r := Real.rpow_pos_of_pos hl _
  have hs₀ := ENNReal.toReal_nonneg (a := S)
  have hf : fieldNorm n h κ K ≠ ⊤ := by
    intro hf
    have hp : ENNReal.ofReal ((r/h)^n) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    apply hS
    change zeroFieldNorm n r K + ENNReal.ofReal ((r/h)^n) * fieldNorm n h κ K = ⊤
    rw [hf,ENNReal.mul_top hp,add_top]
  have hp := ht hL he K hh hS
  have hα (ζ) : 0 < fluctReg κ α (Z ζ) :=
    mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have H := regulator_bound h₁ hk (show κ ≤ budget K₁ σ by linarith) hk'
    hL he M hx.2 (0 : Field σ hσ X)
  have H₂ := regulator_bound h₁ (show 0 < 2*κ by positivity) hk₂
    (show κ' ∈ Set.Ioc 0 (2*κ) from ⟨hk'.1,by linarith [hk'.2]⟩)
    hL he M hx.2 (0 : Field σ hσ X)
  have hi : Integrable (fun ζ => largeReg (2*κ) (Z ζ)) M.P := by
    simpa only [add_zero] using H₂.1
  let b := fun ζ => A * fluctReg κ α (Z ζ) * S.toReal
  have hb : Integrable b M.P := (H.2.1.const_mul A).mul_const _
  have hb₀ (ζ) : 0 ≤ b ζ := mul_nonneg (mul_pos hA (hα ζ)).le hs₀
  have hjet (ζ) : fieldJet n r K (Z ζ) ≤ ENNReal.ofReal (b ζ) := by
    unfold b
    rw [ENNReal.ofReal_mul (mul_pos hA (hα ζ)).le, ENNReal.ofReal_toReal hS]
    exact hp _
  obtain ⟨hI,hd,hb'⟩ := average_jet K (trace_bound_uniform hs) h r κ hh hr hk hf hi b hb hjet hb₀
  refine ⟨hI,hd,fun ζ => (hp ζ).trans ?_,hb'.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hab (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le)) zero_le
  · rw [← ENNReal.ofReal_toReal hS,← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold b
    rw [integral_mul_const,integral_const_mul]
    have hle : (∫ ζ, fluctReg κ α (Z ζ) ∂M.P) ≤ 2^X.card := H.2.2.2.2.1
    exact (le_of_eq (by unfold B; ring : _ = B * (∫ ζ, fluctReg κ α (Z ζ) ∂M.P) * S.toReal)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hB.le) hs₀)

end
end ConformalPhi4.BMS.Order
