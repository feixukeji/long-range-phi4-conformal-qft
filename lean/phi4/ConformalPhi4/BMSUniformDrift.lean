import ConformalPhi4.BMSConcreteBK

/-! 保留固定磨光核和振幅上界，将 C6 的误差常数取为与 ε 无关。 -/

open MeasureTheory
namespace ConformalPhi4.BMS
open Flow Flow.FC
noncomputable section

theorem scaled_UOk {G : Sm} {t hi K : ℝ} (ht : 0 ≤ t) (hb : t ≤ hi)
    (H : Cov141.UOk (Cov141.cv volume (G : E3 → ℝ)) K) :
    Cov141.UOk (Cov141.cv volume ((t • G : Sm) : E3 → ℝ)) (hi^2*K) := by
  let u := Cov141.cv volume (G : E3 → ℝ)
  have he : Cov141.cv volume ((t • G : Sm) : E3 → ℝ) = fun z => t^2 * u z := by
    funext z
    unfold u Cov141.cv
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
      change t * (G : E3 → ℝ) y * (t * (G : E3 → ℝ) (z-y)) = _
      ring)
  have hd (f : E3 → ℝ) (a : E3) :
      Cov141.d2 (fun z => t^2 * f z) a = fun z => t^2 * Cov141.d2 f a z := by
    funext z
    unfold Cov141.d2
    ring
  have hK := H.K0
  have ht' := pow_le_pow_left₀ ht hb 2
  rw [he]
  refine ⟨continuous_const.mul H.cont, fun x => congrArg (t^2 * ·) (H.even x),
    fun x hx => by rw [show u x = 0 from H.supp _ hx, mul_zero], ?_, ?_, ?_⟩
  · intro x
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul ht' (H.bd x) (abs_nonneg _) (sq_nonneg _)
  · intro a z
    rw [hd, abs_mul, abs_of_nonneg (sq_nonneg _), mul_assoc (hi^2)]
    exact mul_le_mul ht' (H.bd2 a z) (abs_nonneg _) (sq_nonneg _)
  · intro a b z
    rw [hd, hd, abs_mul, abs_of_nonneg (sq_nonneg _), mul_assoc (hi^2), mul_assoc (hi^2)]
    exact mul_le_mul ht' (H.bd4 a b z) (abs_nonneg _) (sq_nonneg _)

def smoothingMass (r : Sm) := ∫ x, |Cov141.cv volume (r : E3 → ℝ) x|

theorem smoothing_WOk (D : CD) :
    Cov141.WOk volume (Cov141.cv volume (D.ρ : E3 → ℝ)) (smoothingMass D.ρ) := by
  have hw : Cov141.WOk (volume : Measure E3) D.ρ (CD.n1 D.ρ) :=
    ⟨sm_cont _, D.ρe, fun z hz => D.ρs z (lt_trans (by norm_num) hz), D.ρ1, le_rfl⟩
  refine ⟨Cov141.cv_cont (sm_cont _) D.ρs, ?_, ?_, ?_, le_rfl⟩
  · rw [Cov141.cv_eq_sm]
    exact Cov141.sm_even hw D.ρe _
  · intro x hx
    rw [Cov141.cv_eq_sm]
    exact Cov141.sm_supp D.ρs D.ρs 1 (by norm_num; linarith)
  · have h := integral_convolution (μ := (volume : Measure E3)) (ν := volume)
      (ContinuousLinearMap.mul ℝ ℝ) D.int_ρ D.int_ρ
    rw [D.ρ1] at h
    exact h.trans (one_mul (1:ℝ))

def driftCap (L : ℕ) (K₀ Kr K W : ℝ) :=
  max (K₀ * (L : ℝ) ^ (3/2 : ℝ)) (max (Kr * Real.log L)
    (max ((K₀+Kr) * Real.log L) (288 * (((L:ℝ)^2)^2 + 1) * (K * W * (W*K + K)))))

def refCoef (D : CD) (L : ℕ) :=
  Cov141.referenceA volume (2 * D.Δ) (Cov141.cv volume (D.g : E3 → ℝ)) L

namespace RG

variable {s : RG}

/-- 确定各层的协方差。 -/
structure Normalized (J : ℕ → s.Shell) (D : CD) : Prop where
  delta : D.Δ = s.d
  gamma : ∀ i, ((J i).D.Γ : E3 → ℝ) = noiseGamma D s.L i
  wick : ∀ i, ((J i).D.C : E3 → ℝ) = noiseCovariance D s.L i
  next : ∀ i, ((J i).D.Cp : E3 → ℝ) = noiseCovariance D s.L (i+1)

theorem Normalized.gap {J : ℕ → s.Shell} {D : CD} (H : Normalized J D)
    (B : s.Box) (P : CPar) (hL : 180 ≤ s.L) (hε : s.ε ≤ 1/5)
    {K W Kr : ℝ} (hu : Cov141.UOk (Cov141.cv volume (D.g : E3 → ℝ)) K)
    (hw : Cov141.WOk volume (Cov141.cv volume (D.ρ : E3 → ℝ)) W)
    (hr : |refCoef D s.L| ≤ Kr * Real.log s.L) :
    ∀ k, |(J k).av - refCoef D s.L| ≤ driftCap s.L s.K₀ Kr K W * s.decay k := by
  have hd : D.Δ = (3-s.ε)/4 := H.delta
  have hlo : 7/10 ≤ D.Δ := by linarith
  have hhi : D.Δ ≤ 3/4 := by linarith [s.pos]
  have he (k : ℕ) : (J k).av = 36 * ∫ x : E3, covariancePower s.L D.Δ
      ⟨noiseCovariance D s.L k, noiseCovariance D s.L (k+1)⟩ 2 x := by
    unfold Shell.av CovarianceData.cov
    rw [H.delta, H.wick, H.next]
  have h0 := ((J 0).coefficients B).1
  rw [he] at h0
  have h := (noiseCovariance_referenceA_gap_all D P s.odd hL hlo hhi hu hw h0 hr).2
  have hpow : (s.L : ℝ) ^ (2*D.Δ) ≤ (s.L : ℝ)^2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le s.L1 (by linarith)
  have hk := hu.K0
  have hw' := hw.W0
  intro k
  rw [he]
  refine (h k).trans (mul_le_mul_of_nonneg_right ?_ (s.decay_unit k).1)
  unfold driftCap
  refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
  apply max_le_max le_rfl
  gcongr

end RG
end
end ConformalPhi4.BMS
