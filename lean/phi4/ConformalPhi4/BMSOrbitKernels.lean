import ConformalPhi4.BMSOrbitEstT

/-! 从零核出发的每个有限层，未加权代表本质有界。这里的界无需对层数一致。 -/
open MeasureTheory MeasureTheory.Measure
open scoped ENNReal
namespace ConformalPhi4.BMS
open Flow Flow.FC Tiling Classical
noncomputable section

def FiniteKernel (w : WeightedKernels) : Prop :=
  ∀ p, ∃ C : ℝ, ∀ᵐ x : R3, ‖w.data p x‖ ≤ ‖x‖ ^ kernelExponent p * C

namespace FiniteKernel

variable {w v : WeightedKernels}

theorem of_rep (h : ∀ p, ∃ C : ℝ, ∀ᵐ x : R3, ‖w.rep p x‖ ≤ C) : FiniteKernel w := by
  intro p
  obtain ⟨C,hC⟩ := h p
  refine ⟨C,?_⟩
  filter_upwards [w.weight_rep p,hC] with x hx hu
  rw [← hx,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg (norm_nonneg _) _)

theorem bound (hw : FiniteKernel w) (p : Fin 3) :
    ∃ C : ℝ, ∀ᵐ x : R3, ‖w.rep p x‖ ≤ C := by
  obtain ⟨C,hC⟩ := hw p
  refine ⟨C,?_⟩
  have h0 : ∀ᵐ x : R3 ∂volume, x ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton _)
  filter_upwards [w.weight_rep p,hC,h0] with x hx hu hn
  have he := Real.rpow_pos_of_pos (norm_pos_iff.mpr hn) (kernelExponent p)
  rw [← hx,norm_smul,Real.norm_of_nonneg he.le] at hu
  exact le_of_mul_le_mul_left hu he

theorem zero : FiniteKernel 0 := of_rep fun p => ⟨0,
  (WeightedKernels.rep_zero p).mono fun _ he => by rw [he,norm_zero]⟩

theorem add (hw : FiniteKernel w) (hv : FiniteKernel v) : FiniteKernel (w + v) := by
  intro p
  obtain ⟨C,hC⟩ := hw p
  obtain ⟨D,hD⟩ := hv p
  refine ⟨C+D,?_⟩
  filter_upwards [Lp.coeFn_add (w.data p) (v.data p), hC, hD] with x hx hu ht
  change ‖(w.data p + v.data p) x‖ ≤ _
  rw [hx,Pi.add_apply,mul_add]
  exact (norm_add_le _ _).trans (add_le_add hu ht)

theorem dilate (hw : FiniteKernel w) {L : ℝ} (hL : 1 ≤ L) (d : ℝ) :
    FiniteKernel (w.dilate L d hL) := by
  intro p
  let c := L ^ (2 * ((p.val:ℝ)+1) * d - kernelExponent p)
  have hp := zero_lt_one.trans_le hL
  have he : ((w.dilate L d hL).data p : R3 → ℂ) =ᵐ[volume] w.dilatedData L d p := by
    unfold WeightedKernels.dilate
    have hsm := quasiMeasurePreserving_smul (volume : Measure R3) hp.ne'
    have hm : AEStronglyMeasurable (w.dilatedData L d p) volume :=
      ((Lp.aestronglyMeasurable (w.data p)).comp_quasiMeasurePreserving hsm).const_smul c
    apply MemLp.coeFn_toLp
    apply memLp_top_of_bound hm (‖c‖ * lpNorm (w.data p : R3 → ℂ) ∞ volume)
    filter_upwards [hsm.ae (ae_le_lpNorm_exponent_top (Lp.memLp (w.data p)))] with x hx
    change ‖c • w.data p (L • x)‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  obtain ⟨C,hC⟩ := hw p
  refine ⟨‖c‖ * L ^ kernelExponent p * C,?_⟩
  filter_upwards [he, (quasiMeasurePreserving_smul volume hp.ne').ae hC] with x hx hu
  rw [hx]
  change ‖c • w.data p (L • x)‖ ≤ _
  rw [norm_smul]
  refine (mul_le_mul_of_nonneg_left hu (norm_nonneg c)).trans_eq ?_
  rw [norm_smul,Real.norm_of_nonneg hp.le,Real.mul_rpow hp.le (norm_nonneg _)]
  ring

theorem covariance {K₁ e : ℝ} {σ L : ℕ} {D : CovarianceData K₁ σ L e} (hL : 0 < L)
    (hw : CovarianceKernels L e D.cov w) : FiniteKernel w := by
  apply of_rep
  intro p
  let f := covariancePower L (scalingDimension e) D.cov (p.val+1)
  have hc : Continuous f :=
    ((continuous_const.mul ((sm_cont D.C).comp (continuous_const_smul _))).pow _).sub ((sm_cont D.Cp).pow _)
  have hs : HasCompactSupport f := HasCompactSupport.intro (isCompact_closedBall (0:E3) 1)
    (fun x hx => covariancePower_zero_of_norm D hL _ (le_of_lt (by
      simpa [Metric.mem_closedBall,dist_zero_right] using hx)))
  obtain ⟨C,hC⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨C,(hw p).mono fun x hx => by rw [hx,Complex.norm_real]; exact hC _⟩

theorem pair {X : Finset Blk} (hw : FiniteKernel w) (p : Fin 3) :
    MemLp (fun z : E3 × E3 => w.rep p (WithLp.toLp 2 (z.1-z.2))) ∞ (volume.restrict (tX X)) := by
  have hm : Measurable (w.rep p) := by
    apply Measurable.indicator _ Metric.isOpen_ball.measurableSet
    exact ((measurable_norm.pow_const (kernelExponent p)).inv).smul
      (Lp.stronglyMeasurable (w.data p)).measurable
  have hd : Measure.QuasiMeasurePreserving (fun z : E3 × E3 => z.1-z.2)
      (volume : Measure (E3 × E3)) volume := by
    rw [Measure.volume_eq_prod]
    exact quasiMeasurePreserving_fst.comp
      (measurePreserving_sub_prod (volume : Measure E3) volume).quasiMeasurePreserving
  have he := (PiLp.volume_preserving_toLp (ι := Fin 3)).quasiMeasurePreserving.comp hd
  obtain ⟨C,hC⟩ := hw.bound p
  exact memLp_top_of_bound (hm.comp he.measurable).aestronglyMeasurable C
    (ae_restrict_of_ae (he.ae hC))

end FiniteKernel

theorem Orbit.finiteKernel {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
    (O : Orbit P e) (i : ℕ) : FiniteKernel (O.x i).w := by
  induction i with
  | zero => rw [O.init_w]; exact FiniteKernel.zero
  | succ i ih =>
    rw [O.step]
    exact (FiniteKernel.covariance (D := (O.J i).D) P.odd.pos (O.J i).hv).add
      (ih.dilate P.L1.le (scalingDimension e))

end
end ConformalPhi4.BMS
