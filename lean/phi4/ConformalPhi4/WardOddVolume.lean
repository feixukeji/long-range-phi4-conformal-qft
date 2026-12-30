import ConformalPhi4.WardOddScale
import ConformalPhi4.WardDefectComparison

/-! Pass to infinite volume at fixed n. The support and dominating
function for the fluctuation integral are independent of the torus. -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume
open Ward1 (BC Gf Jf KK XX V1 v1)
set_option maxHeartbeats 1500000
variable {D : DCutoff} {Δ g μ c : ℝ} {L n m q M : ℕ}
  {C : Sm} {j χ : E3 → ℝ} {γ : Measure Sm} {f : Test}
variable {ρ : Mollifier R3} {N : BMS.NoiseBasis ρ} {P : BMS.Plan N}
  {ε : ℝ} {A : D.Dynamics P ε} {B C' : ℝ} {U : PairPlan P}
  {F : Dynamics.Frame A g μ C' B}
open Dynamics BMS
open Dynamics.Initial (probeMean)

variable {Γ : ℕ → Measure Sm} {u : ℕ → Law}
  (law : ∀ q, D.Gaussian (scalingDimension ε) P.L (n+1) q (Γ q))
  (hu : ∀ q, D.IsCut (scalingDimension ε) g μ P.L n 1 q (u q))
  (hg : 0 < g) (hf : HasCompactSupport f)

include law hu hg hf in
theorem ibp_cut (A : D.Dynamics P ε) :
    ∀ᶠ q in atTop, response (u q) f f = variance D (scalingDimension ε) P.L n 1 f -
      ((P.L:ℝ)^(3-(scalingDimension ε)))^n * ∫ x, probeMean A f n x *
        sample Γ (weightAt D (scalingDimension ε) g μ P.L n 1 f)
          (fun φ => v1 g μ (D.P (scalingDimension ε) 0 1 0) ((φ : E3 → ℝ) (barePoint ((P.L:ℝ)^n) x))) q := by
  let Λ := (P.L:ℝ)^n
  have hp : 0 < Λ := pow_pos (zero_lt_one.trans P.L1) _
  let j := bareSource Λ (scalingDimension ε) f
  filter_upwards [inside_eventually P.odd.pos n 1 hf,eventually_ge_atTop 1] with q hq h₁
  have hb (x) (hx : j x ≠ 0) : ‖x‖ ≤ side P.L (n+1) q/8 := by
    have he : f (Λ⁻¹ • euclid x) ≠ 0 := by
      unfold j at hx
      rw [bareSource,nextSource,Function.comp_apply,map_smul euclid] at hx
      exact right_ne_zero_of_mul hx
    have ht : Λ * ‖Λ⁻¹ • euclid x‖ ≤ _ := hq _ (subset_tsupport _ he)
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,mul_inv_cancel_left₀ hp.ne'] at ht
    exact ((pi_norm_le_iff_of_nonneg (norm_nonneg (euclid x))).mpr
      (fun i => PiLp.norm_apply_le (euclid x) i)).trans ht
  have hj : Continuous j := sm_cont (bareTest Λ (scalingDimension ε) f)
  have he := odd_finite P.odd.pos (dim_lower A) hg (law q) h₁ (bareSource_BC hp (scalingDimension ε) hf) hj hb μ
  rw [cut_response P.odd.pos hg (hu q) (law q) hf f,← source_pair_eq A,← source_cross_eq A n f
    (fun y => sample Γ (weightAt D (scalingDimension ε) g μ P.L n 1 f)
      (fun φ => v1 g μ (D.P (scalingDimension ε) 0 1 0) ((φ : E3 → ℝ) y)) q)]
  exact he

include law hu hg hf in
theorem ibp_volume (h₆ : SixAt A g μ) :
    Tendsto (fun q => response (u q) f f) atTop
      (𝓝 (variance D (scalingDimension ε) P.L n 1 f - ((P.L:ℝ)^(3-(scalingDimension ε)))^n *
        ∫ x, probeMean A f n x * (actual D (scalingDimension ε) g μ P.L n 1 Γ f).V (barePoint ((P.L:ℝ)^n) x))) := by
  have hp (q) := (law q).1
  have hx : Measurable (barePoint ((P.L:ℝ)^n)) :=
    ((continuous_const_smul _).comp euclid.symm.continuous).measurable
  have h₁ := (h₆ n 1 Γ law f hf).first g μ (D.P (scalingDimension ε) 0 1 0)
  have hw := weightAt_meas D (scalingDimension ε) g μ P.odd.pos n 1 hf
  obtain ⟨R,M,h⟩ := Initial.boundedTest_of_compact hf
  have hi : Integrable (probeMean A f n) :=
    (Initial.probe_cont A f n).integrable_of_hasCompactSupport (Initial.probe_cpt A h.1 n)
  have ht := h₁.spread hw ((Ward1.v1_cont ..).comp continuous_fst) hx hx hi
  exact ((ht.const_mul _).const_sub _).congr'
    ((ibp_cut law hu hg hf A).mono fun _ hq => hq.symm)

end
end ConformalPhi4.Limit
