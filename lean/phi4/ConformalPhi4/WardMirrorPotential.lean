import ConformalPhi4.WardMirrorKernel

/-! Reflection of covariance sections and of the local Q extraction. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Mirror
noncomputable section
open Flow Flow.FC Tiling Cluster Polymer Reblock Extraction Step Classical
set_option maxHeartbeats 700000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Y Z : Finset Blk} {i : Fin 3}

variable {K₁ e : ℝ} (D : CovarianceData K₁ σ L e)

theorem section_eq (d : ℝ) (n : ℕ) {z : E3} (hz : Correspond i X z) :
    covarianceSection L d D.cov n (mirror i X) z =
      covarianceSection L d D.cov n X (reflectE i z) := by
  let U := {r | (reflectE i z,r) ∈ tX X}
  have hm : MeasurableSet U := measurable_prodMk_left (tX_meas _)
  have hu : {r | (z,r) ∈ tX (mirror i X)} =ᵐ[volume] reflectE i ⁻¹' U :=
    (correspond_ae i X).mono fun _ hr => propext (pair_iff hz hr)
  have hmap : Measure.map (equiv i) (volume.restrict (reflectE i ⁻¹' U)) = volume.restrict U :=
    ((preserves i).restrict_preimage hm).map_eq
  unfold covarianceSection
  rw [Measure.restrict_congr_set hu]
  refine Eq.trans ?_ ((integral_map_equiv (μ := volume.restrict (reflectE i ⁻¹' U)) (equiv i)
    (fun r => covariancePower L d D.cov n (reflectE i z - r))).symm.trans ?_)
  · apply integral_congr_ae
    refine ae_of_all _ fun r => ?_
    change covariancePower L d D.cov n (z-r) =
      covariancePower L d D.cov n (reflectE i z - reflectE i r)
    rw [← sub,covariancePower,covariancePower,← smul]
    simp only [D.reflection_C,D.reflection_Cp]
  · rw [hmap]

variable {l : Blk} {φ : Field σ hσ {l}} {ψ : Field σ hσ {reflectBlock i l}}

lemma Rel.block (h : Rel i φ ψ) :
    blockValue ψ =ᵐ[volume.restrict (cb (reflectBlock i l))]
      fun r => blockValue φ (reflectE i r) := by
  have he := h.trace ⟨l,mem_singleton_self _⟩ ⟨_,mem_singleton_self _⟩ rfl (zeroIndex 2)
  simp only [zeroIndex,Pi.zero_apply,pow_zero,one_mul] at he
  exact he

lemma Rel.partial_eq (h : Rel i φ ψ) (j : Fin 3) :
    blockPartial ψ j =ᵐ[volume.restrict (cb (reflectBlock i l))]
      fun r => if j = i then -blockPartial φ j (reflectE i r) else blockPartial φ j (reflectE i r) := by
  have he := h.trace ⟨l,mem_singleton_self _⟩ ⟨_,mem_singleton_self _⟩ rfl
    ⟨Pi.single j 1,mem_mi.mpr (by fin_cases j <;> simp)⟩
  by_cases hj : j = i
  · subst j
    simp only [Pi.single_eq_same,pow_one,neg_one_mul,if_true] at he ⊢
    exact he
  · simp only [Pi.single_eq_of_ne (Ne.symm hj),pow_zero,one_mul,if_neg hj] at he ⊢
    exact he

theorem Rel.extractQ_eq (h : Rel i φ ψ) (d : ℝ) (g : ℂ) (W : Finset Blk) :
    extractQ L d D.cov g (mirror i W) ψ = extractQ L d D.cov g W φ := by
  unfold extractQ
  rw [integral_cb i l _ rfl]
  refine congrArg (g^2 * ·) (integral_congr_ae ?_)
  filter_upwards [h.block,ae_restrict_of_ae (correspond_ae i W)] with r hr hm
  simp only [hr,section_eq D d _ hm]

lemma section_integral (d : ℝ) (i : Fin 3) (W : Finset Blk) (l : Blk) :
    (∫ z in cb (reflectBlock i l), covarianceSection L d D.cov 4 (mirror i W) z) =
      ∫ z in cb l, covarianceSection L d D.cov 4 W z := by
  rw [← (preserves_cb i l _ rfl).map_eq]
  refine Eq.trans ?_ (integral_map_equiv (equiv i) _).symm
  exact integral_congr_ae ((ae_restrict_of_ae (correspond_ae i W)).mono fun _ h => section_eq D d 4 h)

end
end ConformalPhi4.BMS.Mirror
