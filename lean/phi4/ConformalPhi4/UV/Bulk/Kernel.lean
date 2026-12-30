import ConformalPhi4.UV.Bulk.Quotient

/-! 在 tX 上同时估计两个加权核及其差。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Bulk
open BMS Tiling Classical Extraction Polymer Coupling
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
set_option Elab.async false

namespace Bilocal
open MeasureTheory.Measure

variable {b d : ℝ} {w v : WeightedKernels} {p : Fin 3}

def orderK (p : Fin 3) : ℕ := if p = 0 then 0 else 2

def rep (w : WeightedKernels) (p : Fin 3) (y : E3) :=
  w.rep p (WithLp.toLp 2 y) * (‖y‖:ℂ)^orderK p

lemma norm_euclid (y : E3) : ‖y‖ ≤ ‖(WithLp.toLp 2 y : R3)‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (fun i => PiLp.norm_apply_le (WithLp.toLp 2 y : R3) i)

lemma rep_bound {y : E3} (h₀ : ∀ i, y i ≠ 0) {x : ℂ} (hs : 1 ≤ ‖y‖ → x = 0)
    (hb : 0 ≤ b) (hx : ‖‖(WithLp.toLp 2 y : R3)‖ ^ kernelExponent p • x‖ ≤ b) :
    ‖x * (‖y‖:ℂ)^orderK p‖ ≤ b * nk y := by
  by_cases hy : 1 ≤ ‖y‖
  · rw [hs hy,zero_mul,norm_zero]
    exact mul_nonneg hb (nk_nonneg _)
  have ht : 0 < ‖y‖ := norm_pos_iff.mpr fun e => h₀ 0 (by rw [e]; rfl)
  have he : 0 ≤ kernelExponent p := by unfold kernelExponent; positivity
  have h₁ : kernelExponent p - orderK p ≤ 11/4 := by fin_cases p <;> norm_num [kernelExponent,orderK]
  have ha := Real.rpow_le_rpow ht.le (norm_euclid y) he
  rw [norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at hx
  have hu : ‖x‖ ≤ b*‖y‖^(-kernelExponent p) := by
    rw [Real.rpow_neg ht.le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos ht _),mul_comm]
    exact (mul_le_mul_of_nonneg_right ha (norm_nonneg x)).trans hx
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ ‖y‖^orderK p)).trans ?_
  rw [mul_assoc,← Real.rpow_natCast,← Real.rpow_add ht,show -kernelExponent p + (orderK p:ℝ) =
    -(kernelExponent p - orderK p) by ring]
  exact mul_le_mul_of_nonneg_left (le_nk h₀ (lt_of_not_ge hy) h₁) hb

lemma ae_bound (f : Lp ℂ ∞ (volume : Measure R3)) :
    ∀ᵐ y : R3, ‖f y‖ ≤ ‖f‖ := by
  simpa only [Lp.norm_def,lpNorm,if_pos (Lp.aestronglyMeasurable f)] using
    ae_le_lpNorm_exponent_top (Lp.memLp f)

def KernelPair (b d : ℝ) (w v : WeightedKernels) :=
  ∀ p, ‖w.data p‖ ≤ b ∧ ‖v.data p‖ ≤ b ∧ ‖w.data p - v.data p‖ ≤ b*d

lemma rep_near (hh : KernelPair b d w v) (hb : 0 ≤ b) (hd : 0 ≤ d) (p : Fin 3) :
    ∀ᵐ z : E3 × E3, Near (b*nk (z.1-z.2)) d (rep w p (z.1-z.2)) (rep v p (z.1-z.2)) := by
  have hs : Measure.QuasiMeasurePreserving (fun z : E3 × E3 => z.1-z.2)
      (volume : Measure (E3 × E3)) volume := by
    rw [Measure.volume_eq_prod]
    exact quasiMeasurePreserving_fst.comp
      (measurePreserving_sub_prod (volume : Measure E3) volume).quasiMeasurePreserving
  have he := (PiLp.volume_preserving_toLp (ι := Fin 3)).quasiMeasurePreserving.comp hs
  filter_upwards [ae_ne,he.ae (w.weight_rep p),he.ae (v.weight_rep p),he.ae (ae_bound (w.data p)),
    he.ae (ae_bound (v.data p)),he.ae (ae_bound (w.data p-v.data p)),
    he.ae (Lp.coeFn_sub (w.data p) (v.data p))] with z hz h₁ h₂ hu hv hg heq
  let y := z.1-z.2
  have zero (u : WeightedKernels) (hy : 1 ≤ ‖y‖) :
      u.rep p (WithLp.toLp 2 y) = 0 := u.rep_support p (hy.trans (norm_euclid _))
  obtain ⟨h₃,h₄,h₅⟩ := hh p
  constructor
  · exact rep_bound (p := p) hz (zero w) hb ((congrArg norm h₁).trans_le (hu.trans h₃))
  · exact rep_bound (p := p) hz (zero v) hb ((congrArg norm h₂).trans_le (hv.trans h₄))
  · unfold rep
    rw [← sub_mul,mul_right_comm b]
    refine rep_bound (p := p) hz (fun hy => by rw [zero w hy,zero v hy,sub_zero])
      (mul_nonneg hb hd) ?_
    simp only [Function.comp_apply,Pi.sub_apply] at h₁ h₂ heq hg
    rw [heq] at hg
    rw [smul_sub,h₁,h₂]
    exact hg.trans h₅

def CovPair (b d : ℝ) (C D : E3 → ℝ) :=
  ∀ y, Near b d (C y) (D y) ∧ |C 0 - C y| ≤ b*‖y‖^2 ∧ |D 0 - D y| ≤ b*‖y‖^2 ∧
    |(C 0 - C y) - (D 0 - D y)| ≤ b*d*‖y‖^2

lemma CovPair.ratio {C D : E3 → ℝ} (h : CovPair b d C D) {y : E3} (hy : 0 < ‖y‖) :
    Near b d (((C 0-C y)/‖y‖^2:ℝ):ℂ) (((D 0-D y)/‖y‖^2:ℝ):ℂ) := by
  obtain ⟨_,ha,hb,hc⟩ := h y
  apply Near.ofReal
  · rwa [abs_div,abs_of_pos (pow_pos hy 2),div_le_iff₀ (pow_pos hy 2)]
  · rwa [abs_div,abs_of_pos (pow_pos hy 2),div_le_iff₀ (pow_pos hy 2)]
  · rwa [← sub_div,abs_div,abs_of_pos (pow_pos hy 2),div_le_iff₀ (pow_pos hy 2)]

end Bilocal

end
end ConformalPhi4.Flow.FC.UV.Bulk

