import ConformalQFT.BridgeGas
import ConformalPhi4.BMS.Regularity
import ConformalPhi4.UV.Nine

/-! Whole-lattice estimates for an arbitrary point of the reference
box and any shell on the same parameter space. The quadratic term uses
weighted kernels directly, including their singular representatives. -/
namespace ConformalQFT.Lattice.Bridge.End
open MeasureTheory Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option Elab.async false

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
    (A : D.Dynamics P ε) (J : A.S.rg.Shell) (y : A.S.rg.Point)

abbrev background := stepInputK P.L 0 J.D.cov.C (A.S.rg.input y)

lemma estimate :
    LocalEstimates N.K₁ P.K₀ P.Kv P.CL P.A P.κ P.κ' P.c (1/8) P.G
      6 P.L (by decide) ε (D.center P.L ε) 0 J.D J.M :=
  (P.est ε ⟨A.S.small.range.1,A.S.small.bms⟩ _ A.S.range J.D J.M).1

lemma q_regular (X : Finset Blk) (g : ℂ) (w : WeightedKernels) :
    Regular (localQ (hσ := A.S.rg.hσ) (X := X) P.L 0 g J.D.cov.C w) := by
  obtain ⟨k,hk⟩ := Order.StepReg.q_reg (X := X) (hσ := A.S.rg.hσ)
    9 (by decide : 4 ≤ 6) P.odd.pos 0 g w J.D.C
    (fun b hb x hx => (J.D.shortDistance b hb x hx).1) J.D.reflection_C
  exact ⟨Order.nine k,hk⟩

lemma regular (X : Finset Blk) : Regular (background A J y X) := by
  let u := A.S.rg.input y
  have hr := A.S.rg.rem_class y.2.2.1
  by_cases hx : IsPoly P.L 0 X
  · have hv := (A.trace_bound hx.2).potential_regular MeasurableSet.univ u.g u.m (J.D.cov.C 0)
    exact ((q_regular A J X u.g u.w).mul hv.neg.exp).add (hr.regular X hx)
  have hz := stepInputK_supported J.D.cov.C (u := u) hr.support
  rw [show background A J y X = fun _ => 0 from funext (hz X hx)]
  exact Regular.const _

variable (h : A.S.rg.size y ≤ 1)
include h

lemma mass : |y.2.1| ≤ ε := by
  have hb := (A.S.rg.coord y).2.1.trans (mul_le_of_le_one_left A.S.rg.bp.le h)
  refine hb.trans ?_
  change ε ^ (2-1/64:ℝ) ≤ ε
  exact (Real.rpow_le_rpow_of_exponent_ge A.small.pos (A.small.half.trans (by norm_num))
    (by norm_num : (1:ℝ) ≤ 2-1/64)).trans_eq (Real.rpow_one _)

lemma couplings (he : P.A * ε ≤ 1) :
    InCouplingRange P.A (D.center P.L ε) (1/6) (A.S.rg.input y).g (A.S.rg.input y).m := by
  have hu := (A.S.rg.input_adm A.budget.box h).couplings
  exact ⟨hu.1,hu.2.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge A.S.pos (A.S.range.2.trans he) (by norm_num)) P.Ap.le)⟩

theorem bounds (he : P.A * ε ≤ 1) :
    let d := D.center P.L ε
    let K := background A J y
    globalFieldNorm P.L 0 0 A.S.rg.h P.κ K ≤
      ENNReal.ofReal (P.CL * d^(1/2:ℝ)) + ENNReal.ofReal (P.A * d^(3/4-ηB)) ∧
    globalZeroNorm P.L 0 0 A.S.rg.t K ≤
      ENNReal.ofReal (P.CL * d^2) + ENNReal.ofReal (P.A * d^(11/4-ηB)) := by
  intro d K
  let u := A.S.rg.input y
  let Q := fun X (φ : BMS.Field A.S.rg.σ A.S.rg.hσ X) =>
    localQ P.L 0 u.g J.D.cov.C u.w φ *
      Complex.exp (-BMS.potential Set.univ u.g u.m (J.D.cov.C 0) φ)
  have hq (X) (hx : IsPoly P.L 0 X) : Regular (Q X) :=
    (q_regular A J X u.g u.w).mul
      ((A.trace_bound hx.2).potential_regular MeasurableSet.univ _ _ _).neg.exp
  have hu := A.S.rg.input_adm A.budget.box h
  obtain ⟨hf,hz⟩ := (estimate A J).qBound 0 u.g u.m u.w (couplings A y h he) hu.kernels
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
  let F := fun X (f : BMS.Field A.S.rg.σ A.S.rg.hσ X → ℂ) => zeroFieldNorm A.S.rg.t f
  refine le_trans (b := polymerNorm P.L 0 0 ((fun X => F X (Q X)) + (fun X => F X (u.R X))))
    (polymerNorm_mono_poly fun X hx => ?_)
    ((polymerNorm_add_le _ _ _ _ _).trans (add_le_add hz hu.zeroActivity))
  obtain ⟨U,hU⟩ := hq X hx
  obtain ⟨V,hV⟩ := hu.regular X hx
  change zeroFieldNorm _ (fun φ => Q X φ + u.R X φ) ≤ F X (Q X) + F X (u.R X)
  change V.toFun = u.R X at hV
  rw [← hU,← hV]
  exact fieldJet_add_le U V _ _

end
end ConformalQFT.Lattice.Bridge.End
