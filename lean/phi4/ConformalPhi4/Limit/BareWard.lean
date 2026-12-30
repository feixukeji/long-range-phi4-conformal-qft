import ConformalPhi4.Limit.Tails

/-! 命题 6.1 两个生成元的全空间等式。下端写成裸局部观测量之差。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume

def BareIdentity (D : DCutoff) (Δ Λ s : ℝ) (f : Test) (ν : Law)
    (r : ResponseFields) (α : ℝ) (b : R3) :=
  response ν f (direction Δ α b f) =
    (∫ x, coeff α b x * defectPoint D Λ r x) +
      bareUpper D Δ Λ (coeff α b) f r.V + bareInfrared D Δ Λ s α b f r

variable {ρ : Mollifier R3} {N : BMS.NoiseBasis ρ} {P : BMS.Plan N} {D : DCutoff}
  {K : ℝ}

theorem Input.bareWard (h : Input D P) (hm : MarkInput D P K) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (A : D.Dynamics P ε) (g μ : ℝ), A.Critical g μ → 0 < g →
    ∀ (n m : ℕ) (γ : ℕ → Measure Sm), (∀ q, D.Gaussian (BMS.scalingDimension ε) P.L (n+m) q (γ q)) →
    ∀ (u : ℕ → Law), (∀ q, D.IsCut (BMS.scalingDimension ε) g μ P.L n m q (u q)) →
    ∀ ν : Law, IsProbabilityMeasure ν → WeakLim u atTop ν →
    ∀ f : Test, HasCompactSupport f →
      let r := actual D (BMS.scalingDimension ε) g μ P.L n m γ f
      RegularFields r ∧ Tails r (lowerScale P.L n m) ∧
      ∀ α b, BareIdentity D (BMS.scalingDimension ε) ((P.L:ℝ)^n) (lowerScale P.L n m) f ν r α b := by
  filter_upwards [h.tails hm,h.separated] with ε ht hs
  intro A g μ hc hg n m γ law u hu ν hp hw f hf r
  obtain ⟨hr,hi⟩ := ht A g μ hc hg n m γ law f hf
  have hl := (hs A g μ hc hg n m γ law u hu ν hp hw f hf).2
  exact ⟨hr,hi,fun α b => (hl α b).full hr hi⟩

end
end ConformalPhi4.Limit
