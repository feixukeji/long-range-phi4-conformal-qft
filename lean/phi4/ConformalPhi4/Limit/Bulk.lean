import ConformalPhi4.Limit.Q

/-! 固定场上的体活动度极限。把核差放大到 B5 的球，再由精确齐次性还原。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Classical
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  {X : Finset Blk}

def qRef (A : D.Dynamics P ε) (w : WeightedKernels) : Data A := fun _ φ =>
  let g := D.center P.L ε
  localQ P.L 0 g (A.J.D.C : E3 → ℝ) w φ *
    Complex.exp (-potential Set.univ g 0 ((A.J.D.C:E3 → ℝ) 0) φ)

def qPrice (A : D.Dynamics P ε) (φ : BMS.Field A.S.rg.σ A.S.rg.hσ X) :=
  P.CL * (D.center P.L ε)^(1/2:ℝ) * largeReg P.κ φ

lemma qPrice_nonneg (A : D.Dynamics P ε) (φ : BMS.Field A.S.rg.σ A.S.rg.hσ X) :
    0 ≤ qPrice A φ := by
  have := P.Cp
  have := A.S.pos
  unfold qPrice largeReg; positivity

lemma qRef_bound (A : D.Dynamics P ε) {w : WeightedKernels} (hw : FiniteKernel w)
    (hn : w.kernelNorm ≤ P.A) (hx : IsPoly P.L 0 X) (φ : BMS.Field A.S.rg.σ A.S.rg.hσ X) :
    ‖qRef A w X φ‖ ≤ qPrice A φ := by
  let g := D.center P.L ε
  have ht := A.trace_bound hx.2
  have hreg : Regular (qRef A w X) :=
    (ht.localQ_regular 0 g hw (A.bounded_C X)).mul
      (ht.potential_regular MeasurableSet.univ _ _ _).neg.exp
  have hgp : 0 < g := A.S.pos
  have hp := P.Ap
  have hc := P.Cp
  have he : InCouplingRange P.A g (1/6) g 0 := by
    unfold InCouplingRange
    rw [sub_self,norm_zero]; constructor <;> positivity
  have h : large A 0 0 P.κ (qRef A w) ≤ ENNReal.ofReal (P.CL * g^(1/2:ℝ)) :=
    (A.local_est.qBound 0 _ _ w he hn).1
  exact value_bound hreg (by positivity : 0 ≤ P.CL * g^(1/2:ℝ))
    ((le_polymerNorm P.odd.pos le_rfl hx (fun X => fieldNorm A.S.rg.h P.κ (qRef A w X))).trans h) φ

theorem qRef_lipschitz (A : D.Dynamics P ε) {w v : WeightedKernels}
    (hw : FiniteKernel w) (hv : FiniteKernel v) (hx : IsPoly P.L 0 X)
    (φ : BMS.Field A.S.rg.σ A.S.rg.hσ X) :
    ‖qRef A w X φ - qRef A v X φ‖ ≤ ‖w.data-v.data‖ * (qPrice A φ / P.A) := by
  by_cases he : w.data = v.data
  · simp [weighted_ext he]
  have hp := P.Ap
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  let t := P.A/‖w.data-v.data‖
  have ht : 0 < t := by unfold t; positivity
  have h : (dilateDiff t w v).kernelNorm ≤ P.A := by
    rw [diff_norm,abs_of_pos ht,div_mul_cancel₀ _ hn.ne']
  have eq : qRef A (dilateDiff t w v) X φ = (t:ℂ) * (qRef A w X φ - qRef A v X φ) := by
    dsimp only [qRef]
    rw [q_diff A t hw hv hx]
    ring
  have hv' := qRef_bound A (diff_finite t hw hv) h hx φ
  rw [eq,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.le] at hv'
  exact (le_div_iff₀' ht).mpr hv' |>.trans_eq (by unfold t; field_simp)

theorem qRef_limit (A : D.Dynamics P ε) (k : ℕ) (hx : IsPoly P.L 0 X)
    (φ : BMS.Field A.S.rg.σ A.S.rg.hσ X) :
    Converges A (fun i => qRef A (state A k i).w X φ) := by
  apply Converges.of_bound (b := 1/2 * A.S.rg.cw * (qPrice A φ / P.A))
  intro i j
  refine (qRef_lipschitz A (i.2.property.1.finite _) (j.2.property.1.finite _) hx φ).trans ?_
  have h := (A.S.rg.coord (track A k i - track A k j)).2.2.2.trans
    (mul_le_mul_of_nonneg_right (track_diff A k i j) A.S.rg.wp.le)
  have he (i) : (state A k i).w.data = (track A k i).2.2.2.val.val := toWeighted_data _
  rw [he,he,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (div_nonneg (qPrice_nonneg A φ) P.Ap.le)

def bulk (A : D.Dynamics P ε) (k : ℕ) (i : Index A) :=
  A.bulkInput i.2.val.1 i.2.val.2 (i.1+k)

set_option maxHeartbeats 900000 in
theorem bulk_limit (A : D.Dynamics P ε) (k : ℕ) (X : Finset Blk)
    (φ : BMS.Field A.S.rg.σ A.S.rg.hσ X) :
    Converges A (fun i => bulk A k i X φ) := by
  by_cases hx : IsPoly P.L 0 X
  swap
  · refine (Converges.const 0).congr fun i => ?_
    exact (stepInputK_supported _ (i.2.property.1.adm (i.1+k)).support X hx φ).symm
  let g := D.center P.L ε
  let C := (A.J.D.C : E3 → ℝ)
  let c := (g:ℂ)^2 * Complex.exp (-potential Set.univ g 0 (C 0) φ)
  have hg : (g:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr A.S.pos.ne'
  have hc : c ≠ 0 := mul_ne_zero (pow_ne_zero _ hg) (Complex.exp_ne_zero _)
  have hV := (potential_limit (g_limit A k) (m_limit A k) (C 0) φ).neg.cexp
  have hQ := (qRef_limit A k hx φ).div_const c
  refine ((((g_limit A k).pow 2).mul hQ).mul hV |>.add (rem_converges A k hx φ)).congr fun i => ?_
  have he : qRef A (state A k i).w X φ / c = ∫ z in tX X, qTerm (state A k i).w C φ z := by
    apply (div_eq_iff hc).mpr
    dsimp only [qRef]
    rw [localQ,if_pos hx]
    unfold c
    change (g:ℂ)^2 * (∫ z in tX X, qTerm (state A k i).w C φ z) * _ = _
    ring
  rw [he]
  change _ = stepInputK P.L 0 C (state A k i) X φ
  rw [stepInputK,localQ,if_pos hx]; rfl

end
end ConformalPhi4.Limit
