import ConformalPhi4.TheoremDOrbit
import ConformalPhi4.WardActivityQ

/-! At every finite depth the autonomous orbit supplies an actual family of B0 activities. -/

open MeasureTheory Filter
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m : ℝ}

abbrev input (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) := A.S.rg.input (A.path g m k)
abbrev bulkInput (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) :=
  stepInputK P.L 0 (A.J.D.C : E3 → ℝ) (A.input g m k)

theorem local_est (A : D.Dynamics P ε) :
    LocalEstimates N.K₁ P.K₀ P.Kv P.CL P.A P.κ P.κ' P.c (1/8) P.G
      6 P.L (by decide) ε (D.center P.L ε) 0 A.J.D A.J.M :=
  (P.est ε ⟨A.S.small.range.1,A.S.small.bms⟩ _ A.S.range A.J.D A.J.M).1

theorem alpha_nonneg (_A : D.Dynamics P ε) : 0 ≤ fluctuationStrength P.L ε P.κ' :=
  mul_nonneg P.κ'p.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem trace_bound (A : D.Dynamics P ε) {X : Finset Blk} {i : ℕ} (hx : ∀ x ∈ X, x.lev = i) :
    TraceBound A.S.rg.σ A.S.rg.hσ X :=
  A.local_est.traceBound P.κp.le hx A.alpha_nonneg

theorem bounded_C (A : D.Dynamics P ε) (X : Finset Blk) :
    MemLp (fun z : E3 × E3 => ((A.J.D.C : E3 → ℝ) (z.1-z.2) : ℂ)) ∞
      (volume.restrict (tX X)) := by
  have hp : 1 ≤ 2*scalingDimension ε := by unfold scalingDimension; linarith [A.S.small.range.2]
  refine memLp_top_of_bound (Complex.continuous_ofReal.comp
    ((sm_cont A.J.D.C).comp (continuous_fst.sub continuous_snd))).aestronglyMeasurable
      (D.supD []) (Eventually.of_forall fun z => ?_)
  rw [Complex.norm_real,Real.norm_eq_abs,A.wick]
  have h := D.shell_bound hp le_rfl zero_le_one [] (z.1-z.2)
  rw [pw_nil,D.shell_value hp le_rfl zero_le_one] at h
  exact h

namespace Critical
variable (H : A.Critical g m)
include H

theorem finite (k : ℕ) : FiniteKernel (A.input g m k).w := by
  induction k with
  | zero => unfold input; rw [initial]; exact FiniteKernel.zero
  | succ k ih =>
    unfold input
    rw [H.step]
    exact (FiniteKernel.covariance (D := A.J.D) P.odd.pos A.J.hv).add
      (ih.dilate P.L1.le (scalingDimension ε))

theorem couplings (he : P.A * ε ≤ 1) (k : ℕ) :
    InCouplingRange P.A (D.center P.L ε) (1/6) (A.input g m k).g (A.input g m k).m := by
  have h := (H.adm k).couplings
  exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge A.S.pos (A.S.range.2.trans he) (by norm_num)) P.Ap.le)⟩

theorem represents (k : ℕ) :
    ∃ K : ∀ X, Activity A.S.rg.σ A.S.rg.hσ X, (fun X => (K X).toFun) = A.bulkInput g m k := by
  have h (X : Finset Blk) : Regular (A.bulkInput g m k X) := by
    by_cases hx : IsPoly P.L 0 X
    · have ht := A.trace_bound hx.2
      have hq := ht.localQ_regular (L := P.L) 0 (A.input g m k).g (H.finite k) (A.bounded_C X)
      have hr : Regular ((A.input g m k).R X) := (H.adm k).regular X hx
      exact (hq.mul (ht.potential_regular MeasurableSet.univ _ _ _).neg.exp).add hr
    · have hz := stepInputK_supported (A.J.D.C:E3 → ℝ) (u := A.input g m k) (H.adm k).support
      rw [show A.bulkInput g m k X = fun _ => 0 from funext (hz _ hx)]
      exact Regular.const _
  exact ⟨fun X => (h X).choose,funext fun X => (h X).choose_spec⟩

set_option maxHeartbeats 800000 in
theorem input_bounds (he : P.A * ε ≤ 1) (k : ℕ) :
    let b := D.center P.L ε
    let K := A.bulkInput g m k
    globalFieldNorm P.L 0 0 A.S.rg.h P.κ K ≤
      ENNReal.ofReal (P.CL * b^(1/2:ℝ)) + ENNReal.ofReal (P.A * b^(3/4-ηB)) ∧
    globalZeroNorm P.L 0 0 A.S.rg.t K ≤
      ENNReal.ofReal (P.CL * b^2) + ENNReal.ofReal (P.A * b^(11/4-ηB)) := by
  intro b K
  let u := A.input g m k
  let Q := fun X (φ : BMS.Field A.S.rg.σ A.S.rg.hσ X) =>
    localQ P.L 0 u.g (A.J.D.C:E3 → ℝ) u.w φ *
      Complex.exp (-potential Set.univ u.g u.m ((A.J.D.C:E3 → ℝ) 0) φ)
  have hq (X) (hx : IsPoly P.L 0 X) : Regular (Q X) := by
    have ht := A.trace_bound hx.2
    exact (ht.localQ_regular 0 u.g (H.finite k) (A.bounded_C X)).mul
      (ht.potential_regular MeasurableSet.univ _ _ _).neg.exp
  have hu := H.adm k
  obtain ⟨hf,hz⟩ := A.local_est.qBound 0 u.g u.m u.w (H.couplings he k) hu.kernels
  constructor
  · let F := fun X (f : BMS.Field A.S.rg.σ A.S.rg.hσ X → ℂ) => fieldNorm A.S.rg.h P.κ f
    refine le_trans (b := polymerNorm P.L 0 0 ((fun X => F X (Q X)) + (fun X => F X (u.R X))))
      (polymerNorm_mono_poly fun X hx => ?_)
      ((polymerNorm_add_le _ _ _ _ _).trans (add_le_add hf hu.activity))
    obtain ⟨U,hU⟩ := hq X hx
    obtain ⟨V,hV⟩ := hu.regular X hx
    change fieldNorm _ _ (fun φ => Q X φ + u.R X φ) ≤ F X (Q X) + F X (u.R X)
    change V.toFun = u.R X at hV
    rw [← hU,← hV]
    exact fieldNorm_add_le _ _ U V
  · let F := fun X (f : BMS.Field A.S.rg.σ A.S.rg.hσ X → ℂ) => zeroFieldNorm A.S.rg.t f
    refine le_trans (b := polymerNorm P.L 0 0 ((fun X => F X (Q X)) + (fun X => F X (u.R X))))
      (polymerNorm_mono_poly fun X hx => ?_)
      ((polymerNorm_add_le _ _ _ _ _).trans (add_le_add hz hu.zeroActivity))
    obtain ⟨U,hU⟩ := hq X hx
    obtain ⟨V,hV⟩ := hu.regular X hx
    change zeroFieldNorm _ (fun φ => Q X φ + u.R X φ) ≤ F X (Q X) + F X (u.R X)
    change V.toFun = u.R X at hV
    rw [← hU,← hV]
    exact fieldJet_add_le U V _ _

end Critical
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
