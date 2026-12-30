import ConformalPhi4.WardOddVolume
import ConformalPhi4.WardProbeBody

/-! At depth one the single marked step controls the Laplace
transforms of f and 2f uniformly in the starting depth. -/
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

variable (hs : SingleFormula D P ε) (hg : 0 < g) (ctx : F.Context U)

include hs hg ctx in
theorem one_laplace_bound (hf : HasCompactSupport f) :
    ∃ K : ℝ, ∀ (n : ℕ) (u : ℕ → Law), (∀ q, D.IsCut (scalingDimension ε) g μ P.L n 1 q (u q)) →
      1 ≤ volTransform u f ∧ volTransform u f ≤ K := by
  obtain ⟨R,M,h⟩ := Initial.boundedTest_of_compact hf
  obtain ⟨r,hr⟩ := exists_nat_ge (R+2)
  have ht : Initial.TestAt 0 R M f := h
  have hb : BoundedTest R M f := h
  let T := testMass R M
  let K := Real.exp (varianceCost D M T / 2)
  refine ⟨K * (Initial.stepPrice U T * Frame.seedCap D U M r),fun n u hu => ?_⟩
  have he : Encloses (Initial.boxAt 0 r) f := ht.encloses hr
  have hz := hs A g μ hg F.critical n 1 f hf _ (Initial.boxAt_poly P.odd.pos 0 r) he
    (Initial.offset A n f) (Initial.H_shift D (dim_lower A) P.L1.le n f) u hu
  have h₁ := vol_jensen P.odd.pos hg hu hf hz
  have h₀ : volTransform u f = transform A g μ n 1 (Initial.boxAt 0 r) f (Initial.offset A n f) :=
    hz.limUnder_eq
  rw [h₀]
  refine ⟨h₁,?_⟩
  rw [mobile_transform]
  obtain ⟨w,hw,hw₁,hw₂,hw₃⟩ := ctx.seed_cap ht hr n
  have hv := ctx.read_step hw₁ ((ht.encloses hr).located hf) hb.mass hw₂ n hw₃
    (Frame.seedCap_pos D U h.2.1 r).le
  rw [hw] at hv
  have h₂ := variance_bound D (dim_lower A) P.L1 (dim_upper A) hf hb.mass hb.sup n 1
  refine (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le).trans ?_
  exact mul_le_mul (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    ((le_abs_self _).trans h₂) (by norm_num))) hv (abs_nonneg _) (Real.exp_pos _).le

lemma odd_response_bound {ν : Law} [IsProbabilityMeasure ν] (hv : Abstract.HasExp ν)
    (hf : HasCompactSupport f) (hl : 1 ≤ Abstract.lap ν f) :
    |response ν f f| ≤ Abstract.lap ν (f+f) + 1 := by
  have hi : Integrable (fun φ => Real.exp (φ (f+f))) ν := hv _ (by
    simpa using (line_cs hf hf 1))
  rw [response,abs_div,abs_of_pos (zero_lt_one.trans_le hl)]
  refine (div_le_self (abs_nonneg _) hl).trans ?_
  rw [mixedMoment,← Real.norm_eq_abs]
  have hc := integrable_const (μ := ν) (1:ℝ)
  refine (norm_integral_le_of_norm_le (hi.add hc) (ae_of_all _ fun φ => ?_)).trans_eq ?_
  · have hy : |φ f| ≤ Real.exp |φ f| :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    simp only [norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Pi.add_apply,map_add]
    refine (mul_le_mul_of_nonneg_right hy (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    rcases le_total 0 (φ f) with h|h
    · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right zero_le_one
    rw [abs_of_nonpos h,neg_add_cancel,Real.exp_zero]
    exact le_add_of_nonneg_left (Real.exp_pos _).le
  rw [integral_add' hi hc]
  simp only [Abstract.lap,integral_const,probReal_univ,one_smul]

end
end ConformalPhi4.Limit
