import ConformalQFT.BridgeGainSum

/-! # Periodic single-mark contraction for an arbitrary shell (§4.6)

The input and output use the same directional radius. The scale
threshold uses only κ and c. Once the plan is fixed, small ε controls
the zero-field Wick correction uniformly in the cutoff and the shell. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
set_option Elab.async false

namespace Gain

lemma large_scales {κ c : ℝ} (hk : 0 < κ) (hc : 0 < c) :
    ∀ᶠ L : ℕ in atTop, 8*(16:ℝ)^9 ≤ (L:ℝ)^5 ∧
      ∀ ε ∈ Set.Ioc (0:ℝ) (1/5), 4*(L:ℝ)^(1-2*scalingDimension ε) ≤ 1/2 ∧
        (L:ℝ)^(-scalingDimension ε) ≤ 1 ∧
        (L:ℝ)^(-scalingDimension ε)*(5+fee hk/c) ≤ 1/256 := by
  have ht : Tendsto (fun L : ℕ => (L:ℝ)^(-(1/4):ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop
  have hu := ht.mul_const (5+fee hk/c)
  rw [zero_mul] at hu
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (8*(16:ℝ)^9),
    ht.eventually_le_const (by norm_num : (0:ℝ) < 1/8),
    hu.eventually_le_const (by norm_num : (0:ℝ) < 1/256)] with L hl hb hs h
  have hp : 1 ≤ (L:ℝ) := by exact_mod_cast hl
  refine ⟨hb.trans (le_self_pow₀ hp (by decide)),fun ε he => ?_⟩
  have hd : 7/10 ≤ scalingDimension ε := by unfold scalingDimension; linarith [he.2]
  have h₁ := (Real.rpow_le_rpow_of_exponent_le hp
    (show 1-2*scalingDimension ε ≤ -(1/4) by linarith)).trans hs
  have h₂ := Real.rpow_le_rpow_of_exponent_le hp
    (show -scalingDimension ε ≤ -(1/4) by linarith)
  have hf := fee_pos hk
  exact ⟨by linarith only [h₁],by linarith only [h₂,hs],
    (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans h⟩

end Gain

theorem gain_uniform {ρ : Mollifier R3} (N : NoiseBasis ρ) (κ : ℝ) (hk : 0 < κ) :
    ∃ c₀ > (0:ℝ), ∀ c ∈ Set.Ioc 0 c₀, ∀ᶠ L : ℕ in atTop,
    ∀ (P : Plan N), P.L = L → P.κ = κ → P.c = c →
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {D : DCutoff} (A : D.Dynamics P ε), Wide P → Volume.Room A →
    ∀ (J : A.S.rg.Shell) (y : A.S.rg.Point), A.S.rg.size y ≤ 1/4 →
    ∀ {a : ℕ} [NeZero a] [NeZero P.L], 29 ≤ a →
    ∀ {γ : Measure Sm}, GoodLaw A J a γ → ∀ W : Volume.Activities (a*P.L),
    Volume.Local W → Volume.Supported W → Volume.At 0 W →
    ∀ b ≥ (0:ℝ), Mass A (2*P.κ) W b →
    ‖projectValue (P := P) (a := a) γ W‖ ≤ b ∧
    Mass A P.κ (principal A J y γ W - projectValue (P := P) (a := a) γ W •
      principalUnit A J y a) (b/8) := by
  refine ⟨1,one_pos,fun c hc => ?_⟩
  filter_upwards [Gain.large_scales hk hc.1] with L hL P hPL hκ hPc
  subst L κ c
  have hε := eventually_power_le P.coeff (by norm_num : (0:ℝ) < 1/2048)
    (by norm_num : (0:ℝ) < 1)
  filter_upwards [hε] with ε he D A _ room J y hy a _ _ _ γ law W hw hs h0 b _ hb
  rw [Real.rpow_one,Real.rpow_zero,mul_one] at he
  obtain ⟨hd,hr,ht⟩ := hL.2 ε A.S.small.range
  obtain ⟨w,hn,hsum,hjet⟩ := hb
  exact Gain.total A J y (hy.trans (by norm_num)) room.small he hL.1 hd hr ht hs h0 hn hsum
    (fun Y => Gain.avg_periodic law hw (hn Y) (hjet Y))

end
end ConformalQFT.Lattice.Bridge
