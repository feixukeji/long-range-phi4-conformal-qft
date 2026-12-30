import ConformalPhi4.UV.Local

/-! 定理 F 的极限在每个固定正长度上几乎处处有零阶界。
常数不必对长度一致，取二进分解余项的极限时已固定长度。 -/
open MeasureTheory Filter Topology Set
open scoped SchwartzMap ENNReal
namespace ConformalPhi4.Flow.FC.UV
open DCutoff CutMeas Smear FourCov FracGauss
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

def loss (Δ t : ℝ) := t^(3-Δ) * (min 1 t)^(-(7:ℝ))

lemma loss_pos (Δ : ℝ) {t : ℝ} (ht : 0 < t) : 0 < loss Δ t :=
  mul_pos (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos (lt_min one_pos ht) _)

lemma fU_bound {C t : ℝ} {f : 𝓢(R3,ℝ)} (ht : 0 < t) (hc : 0 ≤ C)
    (hf : ∀ x, |f x| ≤ C * (1+‖x‖)^(-(7:ℝ))) (Δ : ℝ) (y : E3) :
    |fU Δ t f y| ≤ loss Δ t * C * ww7 y := by
  have hk := lt_min one_pos ht
  have h₁ : min 1 t * (1 + ‖y‖) ≤ 1 + ‖t • euclid y‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,mul_add,mul_one]
    exact add_le_add (min_le_left _ _)
      (mul_le_mul (min_le_right _ _) (toLp_ge y) (norm_nonneg _) ht.le)
  have h₂ := Real.rpow_le_rpow_of_nonpos (by positivity) h₁ (by norm_num : -(7:ℝ) ≤ 0)
  rw [Real.mul_rpow hk.le (by positivity)] at h₂
  rw [fU,abs_mul,abs_of_pos (Real.rpow_pos_of_pos ht _)]
  exact (mul_le_mul_of_nonneg_left ((hf _).trans (mul_le_mul_of_nonneg_left h₂ hc))
    (Real.rpow_pos_of_pos ht _).le).trans_eq (by unfold loss ww7; ring)

variable {ρ : Mollifier R3} {a ℓ : ℝ} {ha : 0 < a} {D : CD} {π : Law}

def cost (ha : 0 < a) (D : CD) (ρ : Mollifier R3) (ℓ : ℝ) (φ : Field R3) :=
  ∫⁻ y, ENNReal.ofReal (|Xm ha D ρ ℓ φ y| * ww7 y)

lemma cost_meas (ha : 0 < a) (D : CD) (ρ : Mollifier R3) (ℓ : ℝ) :
    Measurable (cost ha D ρ ℓ) :=
  (((continuous_abs.measurable.comp (Xm_joint ha)).mul
    (ww7_cont.measurable.comp measurable_snd)).ennreal_ofReal).lintegral_prod_right'

lemma good_Tm (hℓ : 0 < ℓ) {N : ℕ} {φ : Field R3}
    (h : cost ha D ρ ℓ φ < ENNReal.ofReal (N / loss D.Δ (a*ℓ))) :
    Tm ρ ha φ ∈ goodFields N := by
  have ht := mul_pos ha hℓ
  have hl := loss_pos D.Δ ht
  let p := fun y => |Xm ha D ρ ℓ φ y| * ww7 y
  have hp (y) : 0 ≤ p y := mul_nonneg (abs_nonneg _) (ww7_pos y).le
  have hi : Integrable p := by
    refine ⟨((Xm_cont ha φ).abs.mul ww7_cont).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hp)]
    exact h.trans ENNReal.ofReal_lt_top
  have hb : loss D.Δ (a*ℓ) * (∫ y, p y) ≤ N := by
    rw [mul_comm,← le_div_iff₀ hl,← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp)]
    exact h.le
  constructor
  · intro f C hC hf
    rw [Tm_unit ha D hℓ,← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hi.const_mul (loss D.Δ (a*ℓ) * C))
      (ae_of_all _ fun y => ?_)).trans ?_
    · rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (fU_bound ht hC hf D.Δ y)
        (abs_nonneg _)).trans_eq (by unfold p; ring)
    · rw [integral_const_mul,mul_right_comm]
      exact mul_le_mul_of_nonneg_right hb hC
  · exact compatible_density ((smear_cont ρ ha φ).comp euclid.continuous) fun f => by
      rw [Tm_apply,← int_R3]; rfl

lemma compact_Tm (hℓ : 0 < ℓ) {Q : Law} {B : ℝ} (h : ∫⁻ φ, cost ha D ρ ℓ φ ∂Q ≤ ENNReal.ofReal B)
    {N : ℕ} (hn : 0 < N) :
    (Q.map (Tm ρ ha)) (goodFields N)ᶜ ≤ ENNReal.ofReal (B*loss D.Δ (a*ℓ)/N) := by
  have hl := loss_pos D.Δ (mul_pos ha hℓ)
  have hN : 0 < (N:ℝ) := by exact_mod_cast hn
  rw [Measure.map_apply (Tm_meas ρ ha) (compact_goodFields N).isClosed.measurableSet.compl]
  refine (measure_mono (s := (Tm ρ ha) ⁻¹' (goodFields N)ᶜ) (t := {φ | ENNReal.ofReal (N/loss D.Δ (a*ℓ)) ≤ cost ha D ρ ℓ φ})
    (fun _ hφ => le_of_not_gt fun he => hφ (good_Tm hℓ he))).trans ?_
  refine (meas_ge_le_lintegral_div (cost_meas ..).aemeasurable
    (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top).trans
    ((ENNReal.div_le_div_right h _).trans_eq ?_)
  rw [← ENNReal.ofReal_div_of_pos (by positivity),div_div_eq_mul_div]

variable {Δ g m : ℝ}

theorem IR.ae_good (hπ : IR Δ ρ g m ha π)
    (hdata : HasTheoremFData Δ ρ ha (a ^ (-(3-4*Δ)) * g) (a ^ (-(3-2*Δ)) * m)) :
    ∀ᵐ φ ∂π, ∃ N : ℕ, φ ∈ goodFields N := by
  obtain ⟨s,v,η,mw,ℓ,rfl,hΔ,hS,hW,hN,⟨I⟩,hρ,hℓ,hn,Ba⟩ := hdata
  let b (n : ℕ) := (n:ℝ) + 1
  have hb (n) : 0 < b n := by unfold b; positivity
  have ht : Tendsto b atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  obtain ⟨⟨ν,hν⟩,hl⟩ := hπ.2 irCutoff b hb ht
  obtain ⟨b₀,B,hB⟩ := cut_mom ha hΔ hS hW hN I hρ hℓ hΔ.rad hn Ba irCutoff
  have pp := hπ.1
  have pn (n) := (hν n).prob
  rw [ae_iff,← nonpos_iff_eq_zero]
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (B*loss s.D.Δ (a*ℓ)/n)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat _)
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop 0] with N hN'
  refine (measure_mono (s := {φ | ¬ ∃ K, φ ∈ goodFields K}) (t := (goodFields N)ᶜ) (fun φ hφ hmem => hφ ⟨N,hmem⟩)).trans
    (Limit.compact_pass (hl ν hν) (compact_goodFields N) ?_)
  filter_upwards [ht.eventually_ge_atTop b₀] with n hn'
  obtain ⟨μ,T,hμ,_,hT,_,he⟩ := hν n
  have hTe : T = Tm ρ ha := funext fun φ => ContinuousLinearMap.ext fun f =>
    (hT φ f).trans (Tm_apply ρ ha φ f).symm
  rw [he,hTe]
  exact compact_Tm (D := s.D) hℓ (hB _ (hb n) hn' _ hμ) hN'

end
end ConformalPhi4.Flow.FC.UV
