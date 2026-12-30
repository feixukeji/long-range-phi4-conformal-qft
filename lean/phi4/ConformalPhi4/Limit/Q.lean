import ConformalPhi4.Limit.Extraction

/-! 对固定 X,φ 用 B5 证明 Q 对体核的连续性。有限时刻的未加权核
只用于证明可积，差的大小全程按加权 L∞ 范数估计。 -/
open MeasureTheory MeasureTheory.Measure Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Classical
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  {X : Finset Blk} {σ : ℕ} {hσ : 2 ≤ σ}

def qTerm (w : WeightedKernels) (C : E3 → ℝ) (φ : BMS.Field σ hσ X) (z : E3 × E3) :=
  let u := fieldValue φ z.1
  let v := fieldValue φ z.2
  let y := z.1 - z.2
  let r : R3 := WithLp.toLp 2 y
  8 * w.rep 0 r * (W33 u v (C 0) (C y) : ℂ) -
    18 * w.rep 1 r * (W22 u v (C 0) (C y) : ℂ) -
    24 * w.rep 2 r * (W11 u v (C 0) (C y) : ℂ)

set_option maxHeartbeats 1300000 in
lemma q_integrable (A : D.Dynamics P ε) {w : WeightedKernels} (hw : FiniteKernel w)
    (hx : Layer X) (φ : BMS.Field A.S.rg.σ A.S.rg.hσ X) :
    IntegrableOn (qTerm w (A.J.D.C : E3 → ℝ) φ) (tX X) := by
  have := finite_pair_volume X
  let μ := (volume : Measure (E3 × E3)).restrict (tX X)
  have hu := (A.trace_bound hx).pair_value Prod.fst continuous_fst
  have hv := (A.trace_bound hx).pair_value Prod.snd continuous_snd
  have hr := SmoothBounded.const_fun (E := BMS.Field A.S.rg.σ A.S.rg.hσ X) (A.bounded_C X)
  have hb (p : Fin 3) := SmoothBounded.const_fun
    (E := BMS.Field A.S.rg.σ A.S.rg.hσ X) (hw.pair (X := X) p)
  have h : SmoothBounded μ (qTerm w (A.J.D.C : E3 → ℝ) (X := X) (hσ := A.S.rg.hσ)) := by
    unfold qTerm W33 W22 W11
    push_cast
    repeat' first
      | exact hu
      | exact hv
      | exact hr
      | exact hb _
      | exact SmoothBounded.const _
      | apply SmoothBounded.add
      | apply SmoothBounded.sub
      | apply SmoothBounded.mul
  obtain ⟨F,_,hf⟩ := h
  exact ((Lp.memLp (F φ)).integrable (by simp)).congr (hf φ)

def dilateDiff (t : ℝ) (w v : WeightedKernels) := (t:ℂ) • (w + (-1:ℂ) • v)

lemma diff_rep (t : ℝ) (w v : WeightedKernels) (p) :
    ∀ᵐ x : R3, (dilateDiff t w v).rep p x = (t:ℂ) * (w.rep p x - v.rep p x) := by
  filter_upwards [Lp.coeFn_smul (t:ℂ) (w.data p + (-1:ℂ) • v.data p),
    Lp.coeFn_add (w.data p) ((-1:ℂ) • v.data p),Lp.coeFn_smul (-1:ℂ) (v.data p)]
    with x ht ha hb
  by_cases h : x ∈ Metric.ball (0:R3) 1
  · simp only [WeightedKernels.rep,Set.indicator_of_mem h]
    change (‖x‖ ^ kernelExponent p)⁻¹ •
      (((t:ℂ) • (w.data p + (-1:ℂ) • v.data p)) x) = _
    rw [ht,Pi.smul_apply,ha,Pi.add_apply,hb,Pi.smul_apply]
    simp only [Complex.real_smul,smul_eq_mul]
    ring
  · simp [WeightedKernels.rep,h]

lemma diff_finite (t : ℝ) {w v : WeightedKernels} (hw : FiniteKernel w) (hv : FiniteKernel v) :
    FiniteKernel (dilateDiff t w v) := by
  apply FiniteKernel.of_rep
  intro p
  obtain ⟨a,ha⟩ := hw.bound p
  obtain ⟨b,hb⟩ := hv.bound p
  refine ⟨‖(t:ℂ)‖ * (a+b),?_⟩
  filter_upwards [ha,hb,diff_rep t w v p] with x h₁ h₂ he
  rw [he,norm_mul]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) (norm_nonneg _)

lemma diff_norm (t : ℝ) (w v : WeightedKernels) :
    (dilateDiff t w v).kernelNorm = |t| * ‖w.data - v.data‖ := by
  rw [← norm_ofWeighted]
  have h : (dilateDiff t w v).data = (t:ℂ) • (w.data - v.data) := by
    funext p
    change (t:ℂ) • (w.data p + (-1:ℂ) • v.data p) = (t:ℂ) • (w.data p - v.data p)
    rw [neg_one_smul,sub_eq_add_neg]
  change ‖(dilateDiff t w v).data‖ = _
  rw [h,norm_smul,Complex.norm_real,Real.norm_eq_abs]

lemma q_diff (A : D.Dynamics P ε) (t : ℝ) {w v : WeightedKernels}
    (hw : FiniteKernel w) (hv : FiniteKernel v) (hx : IsPoly P.L 0 X)
    (φ : BMS.Field A.S.rg.σ A.S.rg.hσ X) (g : ℂ) :
    localQ P.L 0 g (A.J.D.C : E3 → ℝ) (dilateDiff t w v) φ =
      t * (localQ P.L 0 g (A.J.D.C : E3 → ℝ) w φ - localQ P.L 0 g (A.J.D.C : E3 → ℝ) v φ) := by
  have hd : QuasiMeasurePreserving (fun z : E3 × E3 => z.1 - z.2)
      (volume : Measure (E3 × E3)) volume := by
    rw [Measure.volume_eq_prod]
    exact quasiMeasurePreserving_fst.comp
      (measurePreserving_sub_prod (volume : Measure E3) volume).quasiMeasurePreserving
  have he := (PiLp.volume_preserving_toLp (ι := Fin 3)).quasiMeasurePreserving.comp hd
  simp only [localQ,if_pos hx,← mul_sub]
  rw [mul_left_comm (t:ℂ)]
  apply congrArg (g^2 * ·)
  let I := fun u => qTerm u (A.J.D.C : E3 → ℝ) φ
  change (∫ z in tX X, I (dilateDiff t w v) z) =
    (t:ℂ) * ((∫ z in tX X, I w z) - ∫ z in tX X, I v z)
  rw [← integral_sub (f := I w) (g := I v) (μ := volume.restrict (tX X))
    (q_integrable A hw hx.2 φ) (q_integrable A hv hx.2 φ),← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (he.ae (diff_rep t w v 0)),
    ae_restrict_of_ae (he.ae (diff_rep t w v 1)),
    ae_restrict_of_ae (he.ae (diff_rep t w v 2))] with z h₀ h₁ h₂
  simp only [Function.comp_apply] at h₀ h₁ h₂
  simp only [I,qTerm,h₀,h₁,h₂]
  ring

end
end ConformalPhi4.Limit
