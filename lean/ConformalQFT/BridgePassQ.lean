import ConformalQFT.BridgePassInput

/-! B5 controls kernel differences even for singular representatives.
The affine identity is applied to weighted equivalence classes. -/
namespace ConformalQFT.Lattice.Bridge.Pass
open MeasureTheory Filter Topology ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Mesh (Patch large_continuous)
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 6200
set_option Elab.async false

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
    (A : D.Dynamics P ε) (J : A.S.rg.Shell) {X : Finset Blk}

lemma q_scale (g : ℂ) (w : WeightedKernels) (φ : Patch X) :
    localQ P.L 0 g J.D.cov.C w φ = g^2 * localQ P.L 0 1 J.D.cov.C w φ := by
  simp only [localQ,one_pow,one_mul]
  split <;> simp

attribute [local irreducible] BMS.potential localQ

lemma q_diff (hX : IsPoly P.L 0 X) (g : ℂ) (t : ℝ) (w v : WeightedKernels) (φ : Patch X) :
    localQ P.L 0 g J.D.cov.C (Limit.dilateDiff t w v) φ =
      t * (localQ P.L 0 g J.D.cov.C w φ - localQ P.L 0 g J.D.cov.C v φ) := by
  have ha (u r : WeightedKernels) (a b : ℂ) :
      localQ P.L 0 b J.D.cov.C (u+a • r) φ = b^2 * (localQ P.L 0 1 J.D.cov.C u φ +
        a * localQ P.L 0 1 J.D.cov.C r φ) :=
    Order.Line.q_affine (hσ := A.S.rg.hσ) (by decide : 4 ≤ 6) P.odd.pos hX
      (D := J.D.C) (B := N.K₁) (fun i h x hx => (J.D.shortDistance i h x hx).1) J.D.reflection_C
      u r a b φ
  have he : Limit.dilateDiff t w v = (0 : WeightedKernels) + (t:ℂ) • (w + (-1:ℂ) • v) := by
    apply weighted_ext
    change _ = (0 : KernelData) + (Limit.dilateDiff t w v).data
    rw [zero_add]
  rw [he,ha,ha,localQ_zero_kernel,q_scale A J g w,q_scale A J g v]
  ring

def term (g m : ℂ) (w : WeightedKernels) (X : Finset Blk) (φ : Patch X) :=
  localQ P.L 0 g J.D.cov.C w φ *
    Complex.exp (-BMS.potential Set.univ g m (J.D.cov.C 0) φ)

lemma q_bound {g m : ℂ} (hgm : InCouplingRange P.A (D.center P.L ε) (1/6) g m)
    {w : WeightedKernels} (hw : w.kernelNorm ≤ P.A) (hX : IsPoly P.L 0 X) (φ : Patch X) :
    ‖term A J g m w X φ‖ ≤ Limit.qPrice A φ := by
  have hr : Regular (term A J g m w X) := (End.q_regular A J X g w).mul
    ((A.trace_bound hX.2).potential_regular MeasurableSet.univ _ _ _).neg.exp
  have h := ((End.estimate A J).qBound 0 g m w hgm hw).1
  have := P.Cp
  have := A.S.pos
  exact Limit.value_bound hr (by positivity : 0 ≤ P.CL * (D.center P.L ε)^(1/2:ℝ))
    ((le_polymerNorm P.odd.pos le_rfl hX
      (fun Y => fieldNorm A.S.rg.h P.κ (term A J g m w Y))).trans h) φ

lemma q_lip {g m : ℂ} (hgm : InCouplingRange P.A (D.center P.L ε) (1/6) g m)
    (w v : WeightedKernels) (hX : IsPoly P.L 0 X) (φ : Patch X) :
    ‖term A J g m w X φ - term A J g m v X φ‖ ≤
      ‖w.data-v.data‖ * (Limit.qPrice A φ / P.A) := by
  by_cases he : w.data = v.data
  · simp [weighted_ext he]
  have hp := P.Ap
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  let t := P.A/‖w.data-v.data‖
  have ht : 0 < t := by unfold t; positivity
  have h : (Limit.dilateDiff t w v).kernelNorm ≤ P.A := by
    rw [Limit.diff_norm,abs_of_pos ht,div_mul_cancel₀ _ hn.ne']
  have eq : term A J g m (Limit.dilateDiff t w v) X φ =
      (t:ℂ) * (term A J g m w X φ - term A J g m v X φ) := by
    unfold term
    rw [q_diff A J hX]
    ring
  have hv := q_bound A J hgm h hX φ
  rw [eq,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.le] at hv
  exact (le_div_iff₀' ht).mpr hv |>.trans_eq (by unfold t; field_simp)

lemma background_limit (he : P.A * ε ≤ 1) {y : ℕ → A.S.rg.Point} {z : A.S.rg.Point}
    (hb : ∀ n, A.S.rg.size (y n) ≤ 1)
    (hy : Tendsto (fun n => A.S.rg.size (y n-z)) atTop (𝓝 0))
    {φ : ℕ → Patch X} {ψ : Patch X} (hφ : Tendsto φ atTop (𝓝 ψ)) :
    Tendsto (fun n => End.background A J (y n) X (φ n)) atTop (𝓝 (End.background A J z X ψ)) := by
  by_cases hX : IsPoly P.L 0 X
  swap
  · have hz (u : A.S.rg.Point) (p : Patch X) : End.background A J u X p = 0 :=
      stepInputK_supported (u := A.S.rg.input u) J.D.cov.C (A.S.rg.rem_class u.2.2.1).support X hX p
    simp only [hz]
    exact tendsto_const_nhds
  refine Tendsto.add ?_ (remainder_limit A hX hy hφ)
  let w := (A.S.rg.input z).w
  have hq : Tendsto (fun n => localQ P.L 0 (A.S.rg.input (y n)).g J.D.cov.C w (φ n))
      atTop (𝓝 (localQ P.L 0 (A.S.rg.input z).g J.D.cov.C w ψ)) := by
    rw [q_scale A J (A.S.rg.input z).g]
    exact (((couplings A.S.rg hy).1.pow 2).mul
      (((reg_cont (End.q_regular A J X 1 w)).tendsto ψ).comp hφ)).congr
        fun _ => (q_scale A J _ w _).symm
  have hv := hq.mul (potential_limit A hX.2 (J.D.cov.C 0) hy hφ).neg.cexp
  have hc : Continuous (fun p : Patch X => Limit.qPrice A p / P.A) :=
    (continuous_const.mul (large_continuous P.κ)).div_const _
  have h := (kernel_limit A.S.rg hy).mul ((hc.tendsto ψ).comp hφ)
  rw [zero_mul] at h
  refine hv.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h)
  rw [dist_comm,dist_eq_norm]
  exact q_lip A J (End.couplings A (y n) (hb n) he) _ w hX (φ n)

end
end ConformalQFT.Lattice.Bridge.Pass
