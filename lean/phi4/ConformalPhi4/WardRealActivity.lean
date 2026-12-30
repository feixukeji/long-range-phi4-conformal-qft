import ConformalPhi4.WardModeOrbit

/-! Real-valuedness on arbitrary Sobolev fields, including the
a.e.-real, not necessarily pointwise real, bulk kernels. -/
open MeasureTheory Finset Filter
open scoped ComplexConjugate ENNReal Pointwise
namespace ConformalPhi4.BMS.Reality
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 900000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk} {g m : ℂ} {u : StepInput σ hσ}
  {K₁ e : ℝ} {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D}

def RealData (F : RemainderData σ hσ) : Prop := ∀ X φ, conj (F X φ) = F X φ

lemma potential_real (hg : conj g = g) (hm : conj m = m) (Y : Set E3)
    (v : ℝ) (φ : Field σ hσ X) :
    conj (potential Y g m v φ) = potential Y g m v φ := by
  simp only [potential,map_sum,← integral_conj,map_add,map_mul,hg,hm,Complex.conj_ofReal]

lemma localQ_real (hg : conj g = g) {w : WeightedKernels}
    (hw : ∀ p, ∀ᵐ x : R3, (w.rep p x).im = 0) (C : E3 → ℝ) (φ : Field σ hσ X) :
    conj (localQ L 0 g C w φ) = localQ L 0 g C w φ := by
  have hd : Measure.QuasiMeasurePreserving (fun z : E3 × E3 => z.1 - z.2)
      (volume : Measure (E3 × E3)) volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.comp
      (measurePreserving_sub_prod (volume : Measure E3) volume).quasiMeasurePreserving
  have he := (PiLp.volume_preserving_toLp (ι := Fin 3)).quasiMeasurePreserving.comp hd
  have ha (p) : ∀ᵐ z : E3 × E3 ∂volume.restrict (tX X),
      conj (w.rep p (WithLp.toLp 2 (z.1-z.2))) = w.rep p (WithLp.toLp 2 (z.1-z.2)) := by
    apply ae_restrict_of_ae
    exact he.ae (show ∀ᵐ x : R3, conj (w.rep p x) = w.rep p x from
      (hw p).mono fun _ h => Complex.conj_eq_iff_im.mpr h)
  unfold localQ
  split_ifs
  · rw [map_mul,map_pow,hg,← integral_conj]
    refine congrArg (_ * ·) (integral_congr_ae ?_)
    filter_upwards [ha 0,ha 1,ha 2] with z h₀ h₁ h₂
    simp only [map_sub,map_mul,map_ofNat,Complex.conj_ofReal,h₀,h₁,h₂]
  · exact map_zero _

theorem stepInput_real (hr : RealInput L 0 u) (hs : SupportedOnPolymers L 0 u.R) (C : E3 → ℝ) :
    RealData (stepInputK L 0 C u) := by
  intro X φ
  by_cases hx : IsPoly L 0 X
  · obtain ⟨hg,hm,hw,hR⟩ := hr
    have hg' := Complex.conj_eq_iff_im.mpr hg
    have hm' := Complex.conj_eq_iff_im.mpr hm
    rw [stepInputK,map_add,map_mul,localQ_real hg' hw,← Complex.exp_conj,map_neg,
      potential_real hg' hm',Complex.conj_eq_iff_im.mpr (hR X hx φ)]
  · rw [stepInputK_supported C hs X hx φ,map_zero]

lemma real_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℂ}
    (hf : ∀ x, conj (f x) = f x) (a : E) (j : ℕ) (v : Fin j → E) :
    conj (iteratedFDeriv ℝ j f a v) = iteratedFDeriv ℝ j f a v := by
  have he : Complex.conjCLE ∘ f = f := funext hf
  have h := Complex.conjCLE.iteratedFDeriv_comp_left (f := f) (x := a) (i := j)
  rw [he] at h
  exact (congrArg (fun D : E [×j]→L[ℝ] ℂ => D v) h).symm

lemma real_deriv {f : ℝ → ℂ} (hf : ∀ x, conj (f x) = f x) (a : ℝ) (j : ℕ) :
    conj (iteratedDeriv j f a) = iteratedDeriv j f a := by
  rw [iteratedDeriv_eq_iteratedFDeriv]
  exact real_jet hf _ _ _

lemma average {w : ∀ X, Activity σ hσ X} (hw : RealData (fun X => w X)) (μ : Measure Sm) :
    RealData (fun X => meanMark μ (w X)) := by
  intro X φ
  simp only [meanMark,← integral_conj]
  exact integral_congr_ae (ae_of_all _ fun _ => hw _ _)

end
end ConformalPhi4.BMS.Reality
