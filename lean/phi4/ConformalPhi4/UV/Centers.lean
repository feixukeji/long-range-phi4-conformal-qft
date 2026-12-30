import ConformalPhi4.TheoremDOrbit
import ConformalPhi4.Eps155

/-! §8 的参考窗口相交。直接消去随 L 变化的壳积分，留下精确的
L^ε ḡ_L 恒等式。 -/
open MeasureTheory Filter Topology Set
namespace ConformalPhi4.Flow.FC.UV
open DCutoff BMS
noncomputable section
set_option maxHeartbeats 1000000

def coefficient (D : DCutoff) (ε : ℝ) :=
  let u := Cov141.cv volume (D.halfBump : E3 → ℝ)
  512 * 72 * ∫ x, u x * Cov141.PU ((3-ε)/2) u 0 1 x

variable {D : DCutoff} {L M ε : ℝ}

theorem refA_exact (D : DCutoff) (hL : 1 < L) (he : 0 < ε) (he' : ε ≤ 1) :
    D.refA L ε = coefficient D ε * ((1 - (L^ε)⁻¹) / ε) := by
  obtain ⟨K,hK⟩ := D.half_uok
  have hz : (0:ℝ) ∉ uIcc 1 L := by
    rw [uIcc_of_le hL.le]; exact fun h => one_pos.not_ge h.1
  rw [D.refA_half,Cov141.referenceA_eq volume (by simp) (by linarith) hK hL.le,
    integral_rpow (Or.inr ⟨by linarith,hz⟩),Real.one_rpow,
    show 2*((3-ε)/2)-4+1 = -ε by ring,Real.rpow_neg (zero_lt_one.trans hL).le]
  unfold coefficient
  ring

theorem center_exact (D : DCutoff) (hL : 1 < L) (he : 0 < ε) (he' : ε ≤ 1) :
    D.center L ε * L^ε = ε / coefficient D ε := by
  have hl := zero_lt_one.trans hL
  have ht := Real.one_lt_rpow hL he
  have hz := (sub_pos.mpr ht).ne'
  have hp := zero_lt_one.trans ht
  rw [DCutoff.center, refA_exact D hL he he',mul_comm (2:ℝ) ε,Real.rpow_mul hl.le,
    Real.rpow_two,show 1 - (L^ε)⁻¹ = (L^ε-1)/L^ε by field_simp]
  by_cases hc : coefficient D ε = 0
  · simp [hc]
  field_simp

lemma center_error (D : DCutoff) (hL : 1 < L) {K : ℝ} (hk : 0 < K)
    (he : 0 < ε) (he' : ε ≤ 1) (hq : L^ε ≤ 2)
    (ha : Real.log L / K ≤ D.refA L ε ∧ D.refA L ε ≤ K * Real.log L) :
    0 < D.center L ε ∧
    |D.center L ε - ε / coefficient D ε| ≤ (4*K*Real.log L) * ε^2 := by
  have h := reference_coupling_bounds hL he hk ha.1 ha.2 hq
  have hp : 0 < D.center L ε := (div_pos he (by positivity)).trans_le h.1
  have hq' := Real.one_lt_rpow hL he
  have h₁ : L^ε-1 ≤ 2 * (ε * Real.log L) := by
    calc
      _ = L^ε * (1-(L^ε)⁻¹) := by rw [mul_sub,mul_one,mul_inv_cancel₀ (by linarith)]
      _ ≤ L^ε * Real.log (L^ε) := mul_le_mul_of_nonneg_left
        (Real.one_sub_inv_le_log_of_pos (by linarith)) (by linarith)
      _ ≤ _ := by
        rw [Real.log_rpow (zero_lt_one.trans hL)]
        exact mul_le_mul_of_nonneg_right hq (mul_nonneg he.le (Real.log_nonneg hL.le))
  refine ⟨hp,?_⟩
  rw [← center_exact D hL he he',abs_sub_comm,← mul_sub_one,abs_mul,
    abs_of_pos hp,abs_of_pos (sub_pos.mpr hq')]
  exact (mul_le_mul h.2 h₁ (sub_nonneg.mpr hq'.le)
    (by positivity)).trans_eq (by ring)

/-- 任意两个固定实数块长的中心差，常数在 ε 之前取得。 -/
theorem centers_close (hd : ∃ x, D.g x ≠ 0) (hL : 1 < L) (hM : 1 < M) :
    ∃ C > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < D.center L ε ∧
      |D.center L ε - D.center M ε| ≤ C * ε^2 := by
  obtain ⟨K,hk,h⟩ := refA_bounds hd
  have small (t : ℝ) (ht : 1 < t) :
      ∀ᶠ e in 𝓝[>] (0:ℝ), t^e ≤ 2 ∧ e * Real.log t ≤ 1 := by
    have hq := (Real.continuousAt_const_rpow (b := (0:ℝ))
      (zero_lt_one.trans ht).ne').tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    have hm : Tendsto (fun e : ℝ => e * Real.log t) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds
        (s := Ioi (0:ℝ)) (a := 0))).mul_const (Real.log t)
    rw [Real.rpow_zero] at hq
    exact (hq.eventually_le_const one_lt_two).and (hm.eventually_le_const one_pos)
  have hl := Real.log_pos hL
  have hm := Real.log_pos hM
  refine ⟨4*K*Real.log L + 4*K*Real.log M,by positivity,?_⟩
  filter_upwards [small L hL,small M hM,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds one_pos)] with e h₁ h₂ he he'
  have he0 : 0 < e := he
  obtain ⟨hp,hp'⟩ := center_error D hL hk he0 he' h₁.1 (h L e hL.le he0.le he' h₁.2)
  have hq := (center_error D hM hk he0 he' h₂.1 (h M e hM.le he0.le he' h₂.2)).2
  refine ⟨hp,(abs_sub_le _ (e/coefficient D e) _).trans ?_⟩
  rw [abs_sub_comm (e / _),add_mul]
  exact add_le_add hp' hq

theorem common_quartic (hd : ∃ x, D.g x ≠ 0) (hL : 1 < L) (hM : 1 < M) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < D.center L e ∧
      |D.center L e - D.center M e| ≤ 1/32 * e ^ (3/2:ℝ) := by
  obtain ⟨C,_,hc⟩ := centers_close hd hL hM
  filter_upwards [hc,self_mem_nhdsWithin,ev_pow (32*C) (1/2) (by norm_num)]
    with e he h₀ ht
  have hep : 0 < e := h₀
  have hs : C * e^(1/2:ℝ) ≤ 1/32 := by linarith
  refine ⟨he.1,he.2.trans ?_⟩
  rw [show C*e^2 = C * e^(1/2:ℝ) * e^(3/2:ℝ) by
    rw [mul_assoc,← Real.rpow_add hep]; norm_num [Real.rpow_two]]
  exact mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hep.le _)

end
end ConformalPhi4.Flow.FC.UV
