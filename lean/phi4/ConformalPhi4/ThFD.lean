/-
定理 F：停止水平低的概率。
-/
import ConformalPhi4.ThFC
import ConformalPhi4.EnX
import ConformalPhi4.Lemma157

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

open Classical in
section

variable {s : SD} {v : VB s} {b : Sm}

/-- 停止水平低的概率由坏块数的期望控制。 -/
theorem bdm_le (p : Pos) {K ρ : ℕ} (hK : 1 ≤ K) (hKJ : K < s.J) (hρ : s.L ^ s.J ≤ ρ) :
    ENNReal.ofReal ((s.J : ℝ) - K) * bdm v b p K ≤ ENNReal.ofReal (Vq v b (v.W0 b) p ρ) := by
  have hW := v.W0_wt b
  have hJK : (0 : ℝ) < (s.J : ℝ) - K := by have : (K : ℝ) < s.J := by exact_mod_cast hKJ
                                           linarith
  have h1 : ∀ σ, ENNReal.ofReal ((s.J : ℝ) - K) * (indE b p K (Ef (St b (KF s)) σ) σ * v.W0 b σ) ≤ ENNReal.ofReal (xR (St b (K0 s)) σ p ρ : ℝ) * v.W0 b σ := fun σ => by
    rw [← mul_assoc]
    refine mul_le_mul_left ?_ _
    unfold indE
    split_ifs with h
    · rw [mul_zero]; exact bot_le
    · rw [mul_one]
      refine ENNReal.ofReal_le_ofReal ?_
      refine xR_low (K0 s) σ p hK hρ ?_
      rw [Om_K (K' := KF s)]; exact h
  have h2 := xR_ν (b := b) (z := p) hW (K0 s) ρ
  have hm : Measurable fun σ => ENNReal.ofReal (xR (St b (K0 s)) σ p ρ : ℝ) := by
    refine Measurable.ennreal_ofReal ?_
    have e : (fun σ => (xR (St b (K0 s)) σ p ρ : ℝ)) = fun σ => ∑ j ∈ Finset.Icc 1 s.J, ∑ a ∈ bxP s.L j p ρ, {σ | a ∈ Ωf (St b (K0 s)) σ j}ᶜ.indicator (fun _ => (1 : ℝ)) σ := by
      funext σ
      rw [xR]; push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [XB, Finset.card_filter]; push_cast
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Set.indicator_apply]; exact if_congr Iff.rfl rfl rfl
    rw [e]
    exact Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun a _ => measurable_const.indicator (Om_ms b (K0 s) j a).compl
  unfold bdm
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (lintegral_mono h1).trans ?_
  rw [← lint_ν b hW hm, ← ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun σ => Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Vq_eq]
  have := aE_nonneg (b := b) (W := v.W0 b) (z := p) (ρ := ρ); have := eE_nonneg (b := b) (W := v.W0 b) (z := p) (ρ := ρ); have := v.g0
  have : 0 ≤ v.g₀ / 2 * eE b (v.W0 b) p ρ := by positivity
  show xE b (v.W0 b) p ρ ≤ _
  linarith

end

end FC

end Flow

end ConformalPhi4
