import ConformalPhi4.BMSBudgetScalar

/-! 用同一个磨光核、同一个基函数在参数选择前固定 C1–C6 常数。 -/
open MeasureTheory Set
namespace ConformalPhi4.BMS
open Flow Flow.FC
noncomputable section

structure NoiseBasis (ρ : Mollifier R3) where
  ℓ : ℝ
  K₁ : ℝ
  Kr : ℝ
  r : Sm
  G : Sm
  tmin : ℝ
  tmax : ℝ
  K : ℝ
  length : 0 < ℓ
  kp : 0 < K₁
  krp : 0 < Kr
  rc : Cs r
  gc : Cs G
  tpos : 0 < tmin
  trange : tmin ≤ tmax
  gm : 0 < ∫ x, (G : E3 → ℝ) x
  shell : Cov141.UOk (Cov141.cv volume (G : E3 → ℝ)) K

namespace NoiseBasis
variable {ρ : Mollifier R3} (N : NoiseBasis ρ)

abbrev lo := min 1 (1/(4*N.Kr))
abbrev hi := 2*N.Kr
abbrev U := N.tmax ^ 2 * N.K
abbrev W := smoothingMass N.r
abbrev drift (L : ℕ) (K₀ : ℝ) := driftCap L K₀ N.Kr N.U N.W
theorem lo_pos : 0 < N.lo := lt_min one_pos (by have := N.krp; positivity)
theorem hi_pos : 0 < N.hi := mul_pos (by norm_num) N.krp

structure Model (ε : ℝ) (D : CD) : Prop where
  delta : D.Δ = scalingDimension ε
  rho : D.ρ = N.r
  factor : ∃ t ∈ Icc N.tmin N.tmax, D.g = t • N.G
  moll : RhoOf D ρ N.ℓ
  nrm : D.Nrm
  rad : Rad (D.g : E3 → ℝ)
  mass : CD.n1 D.ρ = ∫ y : R3, |ρ.toFun y|
  ref : ∀ L : ℝ, 1 ≤ L → ε * Real.log L ≤ 1 →
    Real.log L / N.Kr ≤ Cov141.referenceA volume ((3 - ε) / 2) (Cov141.cv volume (D.g : E3 → ℝ)) L ∧
    Cov141.referenceA volume ((3 - ε) / 2) (Cov141.cv volume (D.g : E3 → ℝ)) L ≤ N.Kr * Real.log L
  cov : ∀ (_P : CPar) (L : ℕ), Odd L → 180 ≤ L → ∀ i : ℕ,
    ∃ data : CovarianceData N.K₁ 6 L ε,
      (data.Γ : E3 → ℝ) = noiseGamma D L i ∧
      (data.C : E3 → ℝ) = noiseCovariance D L i ∧
      (data.Cp : E3 → ℝ) = noiseCovariance D L (i + 1) ∧ Nonempty (FluctuationLaw data)

theorem exists_basis (ρ : Mollifier R3) :
    ∃ N : NoiseBasis ρ, ∀ ε ∈ Ioc (0:ℝ) (1/5), ∃ D, N.Model ε D := by
  obtain ⟨ℓ,hℓ,K₁,hk,Kr,hr,r,G,l,h,K,rc,gc,lp,lh,gm,hs,H⟩ :=
    exists_normalized_reference_with_shape ρ 6
  refine ⟨⟨ℓ,K₁,Kr,r,G,l,h,K,hℓ,hk,hr,rc,gc,lp,lh,gm,hs⟩, fun ε he => ?_⟩
  obtain ⟨D,hd,hrho,hg,hm,hn,hrad,hM,hα,hc⟩ := H ε he
  exact ⟨D, hd, hrho, hg, hm, hn, hrad, hM, hα, hc⟩

def gbar (D : CD) (L : ℕ) (ε : ℝ) :=
  ((L : ℝ) ^ ε - 1) / ((L : ℝ) ^ (2*ε) * refCoef D L)

variable {N} {D : CD} {ε : ℝ}

theorem Model.uok (H : N.Model ε D) : Cov141.UOk (Cov141.cv volume (D.g : E3 → ℝ)) N.U := by
  obtain ⟨t,ht,hg⟩ := H.factor
  rw [hg]
  exact scaled_UOk (N.tpos.le.trans ht.1) ht.2 N.shell

theorem Model.wok (H : N.Model ε D) : Cov141.WOk volume (Cov141.cv volume (D.ρ : E3 → ℝ)) N.W := by
  unfold W
  rw [← H.rho]
  exact smoothing_WOk D

theorem Model.coupling (H : N.Model ε D) {L : ℕ} (hl : 1 < (L:ℝ))
    (he : 0 < ε) (hq : (L:ℝ)^ε ≤ 2) :
    N.lo * ε ≤ gbar D L ε ∧ gbar D L ε ≤ N.hi * ε ∧
    |refCoef D L| ≤ N.Kr * Real.log L ∧
    (L:ℝ)^ε - 1 = ((L:ℝ)^ε)^2 * refCoef D L * gbar D L ε := by
  have hlp : 0 < (L:ℝ) := zero_lt_one.trans hl
  have hlog : ε * Real.log L ≤ 1 := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hlp _) hq
    rw [Real.log_rpow hlp] at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hα := H.ref L hl.le hlog
  rw [show (3-ε)/2 = 2*D.Δ by rw [H.delta]; unfold scalingDimension; ring] at hα
  have hαp : 0 < refCoef D L := (div_pos (Real.log_pos hl) N.krp).trans_le hα.1
  have hb := reference_coupling_bounds hl he N.krp hα.1 hα.2 hq
  refine ⟨?_, hb.2, by rw [abs_of_pos hαp]; exact hα.2, ?_⟩
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) he.le).trans ?_
    rw [div_mul_eq_mul_div, one_mul]
    exact hb.1
  · unfold gbar
    rw [mul_comm (2:ℝ) ε, Real.rpow_mul hlp.le, Real.rpow_two,
      mul_div_cancel₀ _ (mul_ne_zero (pow_ne_zero _ (Real.rpow_pos_of_pos hlp _).ne') hαp.ne')]

end NoiseBasis
end
end ConformalPhi4.BMS
