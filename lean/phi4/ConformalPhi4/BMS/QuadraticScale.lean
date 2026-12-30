import ConformalPhi4.BMS.QuadraticGeometry

/-! 精确伸缩：旧核按等价类拉回，新核按协方差幂差识别。 -/
open MeasureTheory Finset Filter
open scoped Pointwise
namespace ConformalPhi4.BMS.Order.Interpolation.Quad
open Flow Flow.FC Tiling Classical QEstimate Moment
open private dilate_data_ae from ConformalPhi4.BMSKernel
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option Elab.async false
variable {σ L : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk} {K₁ ε : ℝ}
  {D : CovarianceData K₁ σ L ε} {M : FluctuationLaw D}

def amp (L : ℕ) (ε : ℝ) := (L:ℝ)^(-scalingDimension ε)
def gain (L : ℕ) (ε : ℝ) := (L:ℝ)^(2*scalingDimension ε)
def coupling (L : ℕ) (ε : ℝ) (g : ℂ) : ℂ := ((L:ℝ)^ε:ℝ)*g
def high (D : CovarianceData K₁ σ L ε) (y : E3) := gain L ε * D.cov.C ((L:ℝ) • y)
def transport (ho : Odd L) (ε : ℝ) (w : WeightedKernels) :=
  w.dilate L (scalingDimension ε) (by exact_mod_cast ho.pos)

lemma jac (hl : 0 < L) (ε : ℝ) (g : ℂ) :
    ((L:ℝ):ℂ)^6 * g^2 * (amp L ε:ℂ)^8 = coupling L ε g ^ 2 := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast hl
  have he : (L:ℝ)^6 * (amp L ε)^8 = ((L:ℝ)^ε)^2 := by
    unfold amp
    rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_mul_natCast hp.le,
      ← Real.rpow_natCast (L:ℝ) 6,← Real.rpow_add hp]
    congr 1; unfold scalingDimension; push_cast; ring
  unfold coupling
  rw [mul_right_comm,← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_mul,he]
  push_cast; ring

lemma cancel (hl : 0 < L) (ε : ℝ) : amp L ε ^ 2 * gain L ε = 1 := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast hl
  unfold amp gain
  rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp,
    show -scalingDimension ε * (↑(2:ℕ):ℝ) + 2*scalingDimension ε = 0 by push_cast; ring,Real.rpow_zero]

lemma scale_eq (D : CovarianceData K₁ σ L ε) (hl : 0 < L) (x : E3) :
    remain D ((L:ℝ) • x) = amp L ε ^ 2 * D.cov.Cp x ∧
    ctAt L ε D.cov = amp L ε ^ 2 * D.cov.Cp 0 ∧
    D.cov.C ((L:ℝ) • x) = amp L ε ^ 2 * high D x := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast hl
  have he : amp L ε ^ 2 = (L:ℝ)^(-(2*scalingDimension ε)) := by
    unfold amp; rw [← Real.rpow_mul_natCast hp.le]; congr 1; push_cast; ring
  refine ⟨?_,by rw [he]; rfl,by rw [high,← mul_assoc,cancel hl,one_mul]⟩
  rw [remain,D.covariance_split,inv_smul_smul₀ hp.ne',add_sub_cancel_left,he,StepReg.scale_two]

lemma pull_ae {P : R3 → Prop} (h : ∀ᵐ x, P x) :
    ∀ᵐ z : Pair, P (WithLp.toLp 2 (delta z)) := by
  have hd : Measure.QuasiMeasurePreserving delta (volume : Measure Pair) volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.comp
      (measurePreserving_sub_prod (volume : Measure E3) volume).quasiMeasurePreserving
  exact ((PiLp.volume_preserving_toLp (ι := Fin 3)).quasiMeasurePreserving.comp hd).ae h

lemma rep_scale (ho : Odd L) (ε : ℝ) (w : WeightedKernels) (p : Fin 3) :
    ∀ᵐ z : Pair, (transport ho ε w).rep p (WithLp.toLp 2 (delta z)) =
      ((gain L ε ^ (p.val+1) : ℝ):ℂ) * w.rep p (WithLp.toLp 2 ((L:ℝ) • delta z)) := by
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast ho.pos
  have hp := zero_lt_one.trans_le hl
  refine pull_ae (P := fun x => (transport ho ε w).rep p x =
    ((gain L ε ^ (p.val+1) : ℝ):ℂ) * w.rep p ((L:ℝ) • x)) ?_
  have hne : ∀ᵐ x : R3, x ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton _)
  filter_upwards [hne,(transport ho ε w).weight_rep p,dilate_data_ae hl (scalingDimension ε) w p,
    (Measure.quasiMeasurePreserving_smul volume hp.ne').ae (w.weight_rep p)] with x hx ha hb hc
  have h : (‖x‖ ^ kernelExponent p) • (transport ho ε w).rep p x =
      ((L:ℝ) ^ (2*((p.val:ℝ)+1)*scalingDimension ε-kernelExponent p)) •
        (‖(L:ℝ) • x‖ ^ kernelExponent p) • w.rep p ((L:ℝ) • x) :=
    ha.trans (hb.trans (congrArg (_ • ·) hc.symm))
  have e : (L:ℝ) ^ (2*((p.val:ℝ)+1)*scalingDimension ε-kernelExponent p) *
      ‖(L:ℝ) • x‖ ^ kernelExponent p = ‖x‖ ^ kernelExponent p * gain L ε ^ (p.val+1) := by
    rw [norm_smul,Real.norm_of_nonneg hp.le,Real.mul_rpow hp.le (norm_nonneg _),
      ← mul_assoc,← Real.rpow_add hp,sub_add_cancel,gain,← Real.rpow_mul_natCast hp.le,mul_comm]
    push_cast; congr 2; ring
  rw [smul_smul,e,mul_smul] at h
  rw [Complex.real_smul,Complex.real_smul,Complex.real_smul] at h
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) (kernelExponent p)).ne') h

lemma hom (s u v c r : ℝ) :
    W33 (s*u) (s*v) (s^2*c) (s^2*r) = s^6*W33 u v c r ∧
    W22 (s*u) (s*v) (s^2*c) (s^2*r) = s^4*W22 u v c r ∧
    W11 (s*u) (s*v) (s^2*c) (s^2*r) = s^2*W11 u v c r := by
  unfold W33 W22 W11
  constructor
  · ring
  constructor <;> ring

lemma old_scale (D : CovarianceData K₁ σ L ε) (ho : Odd L) (g : ℂ) (w : WeightedKernels)
    (φ : Field σ hσ Z) :
    ∀ᵐ z : Pair, ((L:ℝ)^6 : ℝ) • density g w (remain D) (background L ε φ) ((L:ℝ) • z) =
      density (coupling L ε g) (transport ho ε w) D.cov.Cp (fieldValue φ) z := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast ho.pos
  have h0 : remain D 0 = amp L ε ^ 2 * D.cov.Cp 0 := (Wick.split D).trans (scale_eq D ho.pos 0).2.1
  filter_upwards [rep_scale ho ε w 0,rep_scale ho ε w 1,rep_scale ho ε w 2] with z ha hb hc
  have hx (x) : background L ε φ ((L:ℝ) • x) = amp L ε * fieldValue φ x := by
    unfold background; rw [inv_smul_smul₀ hp.ne']; rfl
  have hd : delta ((L:ℝ) • z) = (L:ℝ) • delta z := (smul_sub ..).symm
  obtain ⟨h₃,h₂,h₁⟩ := hom (amp L ε) (fieldValue φ z.1) (fieldValue φ z.2)
    (D.cov.Cp 0) (D.cov.Cp (delta z))
  simp only [density,Prod.smul_fst,Prod.smul_snd,hx,hd,h0,(scale_eq D ho.pos _).1,h₃,h₂,h₁,
    ha,hb,hc,Fin.val_zero,Fin.val_one,show (2:Fin 3).val = 2 from rfl,Complex.real_smul]
  push_cast
  rw [← jac ho.pos]
  have he : (amp L ε:ℂ)^2 * (gain L ε:ℂ) = 1 := by exact_mod_cast cancel ho.pos ε
  have h (n : ℕ) : (amp L ε:ℂ)^8 * (gain L ε:ℂ)^(n+1) =
      (amp L ε:ℂ)^6 * (gain L ε:ℂ)^n := by
    rw [pow_succ _ n,show (amp L ε:ℂ)^8 = (amp L ε:ℂ)^6 * (amp L ε:ℂ)^2 by ring]
    linear_combination (amp L ε:ℂ)^6 * (gain L ε:ℂ)^n * he
  have e₂ : (amp L ε:ℂ)^8 * (gain L ε:ℂ)^2 = (amp L ε:ℂ)^4 :=
    (h 1).trans (by linear_combination (amp L ε:ℂ)^4 * he)
  have e₃ : (amp L ε:ℂ)^8 * (gain L ε:ℂ)^3 = (amp L ε:ℂ)^2 :=
    (h 2).trans (by linear_combination (amp L ε:ℂ)^2 * (congrArg (· ^ 2) he))
  have e₁ : (amp L ε:ℂ)^8 * (gain L ε:ℂ) = (amp L ε:ℂ)^6 := by
    linear_combination (amp L ε:ℂ)^6 * he
  generalize (amp L ε:ℂ) = s at *
  generalize (gain L ε:ℂ) = t at *
  linear_combination
    -8 * ((L:ℝ):ℂ)^6 * g^2 * w.rep 0 (WithLp.toLp 2 ((L:ℝ) • delta z)) *
      (W33 (fieldValue φ z.1) (fieldValue φ z.2) (D.cov.Cp 0) (D.cov.Cp (delta z)):ℂ) * e₁ +
    18 * ((L:ℝ):ℂ)^6 * g^2 * w.rep 1 (WithLp.toLp 2 ((L:ℝ) • delta z)) *
      (W22 (fieldValue φ z.1) (fieldValue φ z.2) (D.cov.Cp 0) (D.cov.Cp (delta z)):ℂ) * e₂ +
    24 * ((L:ℝ):ℂ)^6 * g^2 * w.rep 2 (WithLp.toLp 2 ((L:ℝ) • delta z)) *
      (W11 (fieldValue φ z.1) (fieldValue φ z.2) (D.cov.Cp 0) (D.cov.Cp (delta z)):ℂ) * e₃

def fee (D : CovarianceData K₁ σ L ε) (g : ℂ) (φ : Field σ hσ Z) (z : Pair) :=
  g^2 * (localPart (fieldValue φ z.1) (D.cov.Cp 0) (high D (delta z)) (D.cov.Cp (delta z)) : ℂ)

def fresh (D : CovarianceData K₁ σ L ε) (g : ℂ) (v : WeightedKernels) (φ : Field σ hσ Z)
    (z : Pair) :=
  density g v D.cov.Cp (fieldValue φ) z + (fee D g φ z + fee D g φ z.swap)/2

lemma hom_new (u v c r t s : ℝ) :
    created (s*u) (s*v) (s^2*c) (s^2*r) (s^2*t) +
      (localPart (s*u) (s^2*c) (s^2*r) (s^2*t) + localPart (s*v) (s^2*c) (s^2*r) (s^2*t))/2 =
      s^8 * (created u v c r t + (localPart u c r t + localPart v c r t)/2) := by
  obtain ⟨h₃,h₂,h₁⟩ := hom s u v c t
  unfold created localPart
  rw [h₃,h₂,h₁]
  unfold wick4 wick2; ring

lemma born_scale (ho : Odd L) (g : ℂ) {v : WeightedKernels} (hv : CovarianceKernels L ε D.cov v)
    (φ : Field σ hσ Z) :
    ∀ᵐ z : Pair, ((L:ℝ)^6 : ℝ) • born D g (background L ε φ) ((L:ℝ) • z) =
      fresh D (coupling L ε g) v φ z := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast ho.pos
  have h (p) : ∀ᵐ z : Pair, v.rep p (WithLp.toLp 2 (delta z)) =
      ((high D (delta z) ^ (p.val+1) - D.cov.Cp (delta z) ^ (p.val+1) : ℝ) : ℂ) :=
    pull_ae (P := fun x => v.rep p x =
      (covariancePower L (scalingDimension ε) D.cov (p.val+1) (WithLp.ofLp x) : ℂ)) (hv p)
  filter_upwards [h 0,h 1,h 2] with z ha hb hc
  have hx (x) : background L ε φ ((L:ℝ) • x) = amp L ε * fieldValue φ x := by
    unfold background; rw [inv_smul_smul₀ hp.ne']; rfl
  have hd : delta ((L:ℝ) • z) = (L:ℝ) • delta z := (smul_sub ..).symm
  obtain ⟨hr,ht,hs⟩ := scale_eq D ho.pos (delta z)
  have h₁ : high D (delta z.swap) = high D (delta z) := by
    rw [show delta z.swap = -delta z from (neg_sub ..).symm,high,smul_neg,
      show D.cov.C (-((L:ℝ) • delta z)) = _ from even D.C D.reflection_C _]; rfl
  have h₂ : D.cov.Cp (delta z.swap) = D.cov.Cp (delta z) := by
    rw [show delta z.swap = -delta z from (neg_sub ..).symm]
    exact even D.Cp D.reflection_Cp _
  change (D.C:E3 → ℝ) ((L:ℝ) • delta z) = _ at hs
  change (D.Cp:E3 → ℝ) (delta z.swap) = _ at h₂
  simp only [born,Prod.smul_fst,Prod.smul_snd,hx,hd,hr,ht,hs,hom_new]
  simp only [fresh,density,fee,h₁,h₂,Prod.fst_swap,ha,hb,hc,Fin.val_zero,Fin.val_one,
    show (2:Fin 3).val = 2 from rfl,created,Complex.real_smul]
  rw [← jac ho.pos]
  push_cast; ring

end
end ConformalPhi4.BMS.Order.Interpolation.Quad
