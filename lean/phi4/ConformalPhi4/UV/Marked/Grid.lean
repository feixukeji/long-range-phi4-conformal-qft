import ConformalPhi4.UV.Scalar

/-! 二次估计也只需用整数深度的放大。大于参考长度的部分用深度零
和负的有限对数伸缩处理。 -/
open MeasureTheory Filter Topology Set
namespace ConformalPhi4.Flow.FC.UV
open BMS Limit DCutoff
open Abstract (scale scale_apply)
noncomputable section
set_option maxHeartbeats 1400000

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {W : Thresholds P} {w : Weights} {H : Ready W w e} {O : Orbit P e}

theorem split_length (P : Plan N) {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) :
    ∃ n : ℕ, ∃ t : ℝ, Real.exp t ≤ P.L ∧ (Real.exp t)⁻¹ ≤ max 1 N.ℓ ∧
      ((P.L:ℝ)^n)⁻¹ / Real.exp t = a*N.ℓ := by
  have hx := mul_pos ha.1 N.length
  by_cases hh : a*N.ℓ ≤ 1
  · obtain ⟨n,_,t,ht,he⟩ := split_scale P.L1 hx (k := 0) (by simpa using hh)
    have h := Real.exp_le_exp.mpr ht.2
    rw [Real.exp_log (zero_lt_one.trans P.L1)] at h
    exact ⟨n,t,h,(inv_le_one_of_one_le₀ (Real.one_le_exp ht.1)).trans (le_max_left ..),he⟩
  refine ⟨0,Real.log (a*N.ℓ)⁻¹,?_⟩
  rw [Real.exp_log (inv_pos.mpr hx),inv_inv,pow_zero,inv_one,one_div,inv_inv]
  exact ⟨(inv_le_one_of_one_le₀ (le_of_not_ge hh)).trans P.L1.le,
    (mul_le_of_le_one_left N.length.le ha.2).trans (le_max_right ..),rfl⟩

lemma bounded_scale {R M t : ℝ} {f : Test} (hf : BoundedTest R M f)
    (he : 0 < e) (he' : e ≤ 1/5)
    (ht : Real.exp t ≤ (P.L:ℝ)) (hu : (Real.exp t)⁻¹ ≤ max 1 N.ℓ) :
    BoundedTest ((P.L:ℝ) * |R|) ((max 1 N.ℓ)^9 * M) (scale (scalingDimension e) t f) := by
  let u := (Real.exp t)⁻¹
  let v := max 1 N.ℓ
  have hp : 0 < u := inv_pos.mpr (Real.exp_pos _)
  have hv : 1 ≤ v := le_max_left ..
  have hM := hf.2.1
  refine ⟨closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall,by positivity,fun b hb x => ?_⟩
  · have h₀ : f (u • x) ≠ 0 := fun h => hx (by rw [scale_apply,show (Real.exp t)⁻¹ = u from rfl,h,mul_zero])
    have h₁ := hf.1 (subset_tsupport f h₀)
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg hp.le] at h₁
    rw [mem_closedBall_zero_iff]
    exact ((inv_mul_le_iff₀ (Real.exp_pos t)).mp h₁).trans
      (mul_le_mul ht (le_abs_self _) ((norm_nonneg _).trans (hf.1 (subset_tsupport f h₀) |>
        mem_closedBall_zero_iff.mp)) (Nat.cast_nonneg _))
  rw [raw_scale,pa_scl,scl_apply,abs_mul]
  have hΔ : 0 ≤ 3-scalingDimension e ∧ 3-scalingDimension e ≤ 3 := by
    unfold scalingDimension; constructor <;> linarith
  have h₁ : (Real.exp t)^(scalingDimension e-3) ≤ v^3 := by
    rw [← neg_sub,Real.rpow_neg (Real.exp_pos _).le,← Real.inv_rpow (Real.exp_pos _).le]
    exact (Real.rpow_le_rpow hp.le hu hΔ.1).trans
      ((Real.rpow_le_rpow_of_exponent_le hv hΔ.2).trans_eq (by norm_num))
  have h₂ : u^(b 0+b 1+b 2) ≤ v^6 :=
    (pow_le_pow_left₀ hp.le hu _).trans (pow_le_pow_right₀ hv (mem_mi.mp hb))
  rw [abs_of_pos (by positivity : 0 < (Real.exp t)^(scalingDimension e-3) *
    (Real.exp t)⁻¹^(b 0+b 1+b 2))]
  have h₃ := mul_le_mul h₁ h₂ (pow_nonneg hp.le _) (by unfold v; positivity)
  rw [← pow_add] at h₃
  exact mul_le_mul h₃ (hf.2.2 b hb _) (abs_nonneg _) (by positivity)

def GridQuadratic (H : Ready W w e) (O : Orbit P e) :=
  ∀ R M : ℝ, 0 ≤ M → ∃ C ≥ (0:ℝ), ∀ n : ℕ, ∀ f : Test, BoundedTest R M f →
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ j in atTop,
      1 - (finiteChar (H.volumeData O)
        (fU (scalingDimension e) ((P.L:ℝ)^n)⁻¹ (t • f)) j).re ≤ C*t^2

theorem GridQuadratic.box (h : GridQuadratic H O) : BoxQuadratic H O := by
  intro R M hM
  obtain ⟨C,hC,hh⟩ := h ((P.L:ℝ)*|R|) ((max 1 N.ℓ)^9*M) (by positivity)
  refine ⟨C,hC,fun a ha f hf => ?_⟩
  obtain ⟨n,t,h₁,h₂,h₃⟩ := split_length P ha
  have hb := bounded_scale (P := P) hf O.S.sm.range.1 O.S.sm.range.2 h₁ h₂
  filter_upwards [hh n _ hb] with c hc
  rw [← map_smul,fU_scale (inv_pos.mpr (pow_pos (zero_lt_one.trans P.L1) n)),h₃] at hc
  exact hc

end
end ConformalPhi4.Flow.FC.UV
