import ConformalPhi4.WardPhysicalReadings
import ConformalPhi4.Abstract.Assembly

/-! The spectral elimination in §6.2 for the unshifted physical observable.
Only the single-step probe enters its proof. -/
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

open Dynamics.Frame

lemma trajectory_range (A : D.Dynamics P ε) : Abstract.Range P.L (scalingDimension ε) ε :=
  ⟨P.L1,A.S.small.range.1,A.S.small.range.2,rfl⟩

theorem PhysicalReadings.slope_decay (h : PhysicalReadings F f)
    {Γ : ℕ → ℕ → ℕ → Measure Sm} (law : ∀ n l q, D.Gaussian (scalingDimension ε) P.L (n+l) q (Γ n l q))
    {p : Test} (hp : HasCompactSupport p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n l x, |slopeField A g μ Γ p n l x| ≤
      K * ((P.L:ℝ)^(-3*(scalingDimension ε) + 2*Abstract.η))^n := by
  let := A.centerAdd (-1)
  let := A.centerScalar (-1)
  obtain ⟨q,_,u,o,_,hr⟩ := h
  obtain ⟨K,hK,h₁⟩ := o.response (trajectory_range A) (hr Γ law p hp).2.2.2
  exact ⟨K,hK,fun n l x => (h₁ n l x).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (add_nonneg o.gap.hn o.gap.dn) o.rem _) hK)⟩

lemma paired_bound {ν : Law} (hv : Abstract.HasExp ν)
    (hf : HasCompactSupport f) {k : Test} (hk : HasCompactSupport k)
    (hl : 1 ≤ Abstract.lap ν f) :
    |response ν f k| ≤ Abstract.lap ν (f+(1:ℝ) • k) + Abstract.lap ν (f+(-1:ℝ) • k) := by
  have hi (c) := hv _ (line_cs hf hk c)
  rw [response,abs_div,abs_of_pos (zero_lt_one.trans_le hl)]
  refine (div_le_self (abs_nonneg _) hl).trans ?_
  rw [mixedMoment,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hi 1).add (hi (-1))) (ae_of_all _ fun φ => ?_)).trans_eq ?_
  · have hy : |φ k| ≤ Real.exp |φ k| :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    simp only [norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Pi.add_apply,map_add,
      map_smul,smul_eq_mul,one_mul,neg_mul]
    refine (mul_le_mul_of_nonneg_right hy (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,add_comm]
    rcases le_total 0 (φ k) with h|h
    · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (Real.exp_pos _).le
    rw [abs_of_nonpos h]; exact le_add_of_nonneg_left (Real.exp_pos _).le
  rw [integral_add' (hi 1) (hi (-1))]
  rfl

variable (hs : SingleFormula D P ε) (hg : 0 < g) (ctx : F.Context U)
  {z : ℕ → ℕ → Law} {u : ℕ → ℕ → ℕ → Law}
  (cut : ∀ n l q, D.IsCut (scalingDimension ε) g μ P.L n l q (u n l q))
  (first : ∀ n l, IsProbabilityMeasure (z n l) ∧ WeakLim (u n l) atTop (z n l))

include hs hg ctx cut first in
theorem one_response_bound (hf : HasCompactSupport f) {k : Test} (hk : HasCompactSupport k) :
    ∃ K : ℝ, ∀ n, |response (z n 1) f k| ≤ K := by
  obtain ⟨_,h₀⟩ := one_laplace_bound hs hg ctx hf
  obtain ⟨K,h₁⟩ := one_laplace_bound hs hg ctx (line_cs hf hk 1)
  obtain ⟨J,h₂⟩ := one_laplace_bound hs hg ctx (line_cs hf hk (-1))
  refine ⟨K+J,fun n => ?_⟩
  have hp (q) : IsProbabilityMeasure (u n 1 q) := by
    obtain ⟨_,_,_,_,_,_,hq,_⟩ := cut n 1 q
    exact hq
  obtain ⟨hz,hw⟩ := first n 1
  obtain ⟨hv,hl⟩ := (cut_moments hs F.critical hg (cut n 1)).identify hw
  have hb := paired_bound hv hf hk ((h₀ n _ (cut n 1)).1.trans_eq (hl _ hf).symm)
  rw [hl _ (line_cs hf hk 1),hl _ (line_cs hf hk (-1))] at hb
  exact hb.trans (add_le_add (h₁ n _ (cut n 1)).2 (h₂ n _ (cut n 1)).2)

end
end ConformalPhi4.Limit
