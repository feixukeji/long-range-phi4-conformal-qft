import ConformalPhi4.UV.Aligned
import ConformalPhi4.TheoremDWard

/-! 有限前缀上的定理 D 输入。通过第 n 层即可使用第 n 层的盒界。
下列证明沿用 TheoremDInput，但每次递推须缩短前缀。 -/
open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Through
open DCutoff DCutoff.Dynamics BMS Tiling
noncomputable section
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} {k : ℕ}

theorem prev (h : Through A g m (k+1)) : Through A g m k :=
  fun i hi => h i (by omega)

variable (H : Through A g m k)
include H

theorem adm : A.S.rg.Adm (A.input g m k) :=
  A.S.rg.input_adm A.budget.box ((H k le_rfl).trans (by norm_num))

theorem step : A.S.rg.input (A.path g m (k+1)) =
    { A.J.out (A.path g m k) with
      R := relabelRemainder P.L 0 1 (A.J.out (A.path g m k)).R } := by
  rw [path,Function.iterate_succ_apply']
  exact A.J.flow_eq H.adm

theorem quartic : |(A.path g m k).1| ≤ 1/4 * A.S.rg.a :=
  (A.S.rg.coord _).1.trans (mul_le_mul_of_nonneg_right (H k le_rfl) A.S.rg.ap.le)

theorem mass : |(A.path g m k).2.1| ≤ ε := by
  have h := (A.S.rg.coord (A.path g m k)).2.1.trans
    (mul_le_mul_of_nonneg_right (H k le_rfl) A.S.rg.bp.le)
  refine h.trans ((mul_le_of_le_one_left A.S.rg.bp.le (by norm_num)).trans ?_)
  change ε ^ (2-1/64:ℝ) ≤ ε
  exact (Real.rpow_le_rpow_of_exponent_ge A.small.pos
    (A.small.half.trans (by norm_num)) (by norm_num : (1:ℝ) ≤ 2-1/64)).trans_eq
      (Real.rpow_one _)

theorem finite : FiniteKernel (A.input g m k).w := by
  induction k with
  | zero => unfold input; rw [Critical.initial]; exact FiniteKernel.zero
  | succ k ih =>
    unfold input
    rw [H.prev.step]
    exact (FiniteKernel.covariance (D := A.J.D) P.odd.pos A.J.hv).add
      ((ih H.prev).dilate P.L1.le (scalingDimension ε))

theorem couplings (he : P.A * ε ≤ 1) :
    InCouplingRange P.A (D.center P.L ε) (1/6) (A.input g m k).g (A.input g m k).m := by
  have h := (H.adm).couplings
  exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge A.S.pos (A.S.range.2.trans he) (by norm_num)) P.Ap.le)⟩

theorem represents :
    ∃ K : ∀ X, Activity A.S.rg.σ A.S.rg.hσ X, (fun X => (K X).toFun) = A.bulkInput g m k := by
  have h (X : Finset Blk) : Regular (A.bulkInput g m k X) := by
    by_cases hx : IsPoly P.L 0 X
    · have ht := A.trace_bound hx.2
      have hq := ht.localQ_regular (L := P.L) 0 (A.input g m k).g (H.finite) (A.bounded_C X)
      have hr : Regular ((A.input g m k).R X) := (H.adm).regular X hx
      exact (hq.mul (ht.potential_regular MeasurableSet.univ _ _ _).neg.exp).add hr
    · have hz := stepInputK_supported (A.J.D.C:E3 → ℝ) (u := A.input g m k) (H.adm).support
      rw [show A.bulkInput g m k X = fun _ => 0 from funext (hz _ hx)]
      exact Regular.const _
  exact ⟨fun X => (h X).choose,funext fun X => (h X).choose_spec⟩

set_option maxHeartbeats 800000 in
theorem input_bounds (he : P.A * ε ≤ 1) :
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
    exact (ht.localQ_regular 0 u.g (H.finite) (A.bounded_C X)).mul
      (ht.potential_regular MeasurableSet.univ _ _ _).neg.exp
  have hu := H.adm
  obtain ⟨hf,hz⟩ := A.local_est.qBound 0 u.g u.m u.w (H.couplings he) hu.kernels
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

end
end ConformalPhi4.Flow.FC.UV.Through
