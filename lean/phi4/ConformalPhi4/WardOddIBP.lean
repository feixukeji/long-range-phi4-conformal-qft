import ConformalPhi4.Limit.Density

/-! The first integration by parts with the tilted source.
The compact multiplier in XX is the source itself. -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume
open Ward1 (BC Gf Jf KK XX V1 v1)
set_option maxHeartbeats 1500000
variable {D : DCutoff} {Δ g μ c : ℝ} {L n m q M : ℕ}
  {C : Sm} {j χ : E3 → ℝ} {γ : Measure Sm} {f : Test}

def sourceCov (j : E3 → ℝ) (C : Sm) (y : E3) :=
  ∫ x, j x * (C : E3 → ℝ) (x-y)

variable [IsProbabilityMeasure γ] (h : Ward1.GF γ id C) (hj : BC j) (hc : Continuous j)
  (hχ : BC χ) (hχ₀ : ∀ x, 0 ≤ χ x) (hg : 0 < g)
local notation "W" => Gf j χ g μ c

include h hj hc hχ hχ₀ hg in
lemma ibp_weighted (x : E3) :
    j x * (∫ φ : Sm, W φ * (φ : E3 → ℝ) x ∂γ) =
      j x * (∫ y, j y * (C : E3 → ℝ) (x-y)) * (∫ φ, W φ ∂γ) -
      j x * ∫ y, (χ y * (∫ φ : Sm, W φ * v1 g μ c ((φ : E3 → ℝ) y) ∂γ)) *
        (C : E3 → ℝ) (x-y) := by
  let ξ : Fin 3 → E3 → ℝ := fun _ => 0
  have hξ : ∀ i, BC (ξ i) := fun _ => BC.ofCont continuous_zero HasCompactSupport.zero
  have hG := Ward1.um_G (μ := μ) (c := c) h hj hχ hχ₀ hg
  have hV := Ward1.um_V1 (g := g) (μ := μ) (c := c) h (fun _ => continuous_zero) hc hξ hj hχ
  have hv := hG.mul (Ward1.um_v1 (g := g) (μ := μ) (c := c) h)
  let k := KK ξ j C x
  have hk (y : E3) : (k : E3 → ℝ) y = j x * (C : E3 → ℝ) (x-y) := by
    simp [k,Ward1.KK_apply,ξ]
  have hw : BC (fun y => χ y * (k : E3 → ℝ) y) := hχ.mul_cont (sm_cont _)
  have hp (φ : Sm) :
      W φ * (Jf j k - V1 χ g μ c φ k) = Jf j k * W φ -
        ∫ y, (χ y * (k : E3 → ℝ) y) * (W φ * v1 g μ c ((φ : E3 → ℝ) y)) := by
    rw [mul_sub,V1,← integral_const_mul,mul_comm (W φ)]
    exact congrArg (_ - ·) (integral_congr_ae (ae_of_all _ fun _ => by ring))
  have h₁ : Jf j k = j x * ∫ y, j y * (C : E3 → ℝ) (x-y) := by
    rw [Jf,← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y => by dsimp; rw [hk]; ring)
  calc
    _ = ∫ φ, XX ξ j (id φ) x * W (id φ) ∂γ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun φ => by simp [XX,ξ]; ring)
    _ = ∫ φ, W φ * (Jf j k - V1 χ g μ c φ k) ∂γ := Ward1.ibpA h hξ hj hj hχ hχ₀ hg hV x
    _ = _ := by
      simp only [hp]
      erw [integral_sub ((hG.integrable 0).const_mul _) (hv.int_int hw),integral_const_mul,
        hv.swap hw,h₁]
      congr 1
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [id_eq,hk]; ring

end
end ConformalPhi4.Limit
