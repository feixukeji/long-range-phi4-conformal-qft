import ConformalPhi4.PremiseCovarianceModel

/-! Positivity and range of the concrete fluctuation kernels. -/

open Finset MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ContDiff

namespace ConformalPhi4.Flow.FC

open Reveal

/-- Each concrete shell is positive definite on finite collections of points. -/
theorem noiseGamma_positive (D : CD) (P : CPar) {L : ℕ} (hL : Odd L) (h180 : 180 ≤ L) (i : ℕ)
    (S : Finset E3) (r : E3 → ℝ) : 0 ≤ ∑ x ∈ S, ∑ y ∈ S, r x * r y * noiseGamma D L i (x - y) := by
  let μ := (Nz D P hL h180 i).P
  let Z := fun (x : E3) sample => (normalizedNzFull D P hL h180 i sample : E3 → ℝ) x
  let f := fun (x : E3) sample => r x * Z x sample
  have hLp (x : E3) : MemLp (Z x) 2 μ :=
    ((normalizedNzFull_gaussian D P hL h180 i).hasGaussianLaw_eval x).memLp_two
  have hI (x y : E3) : Integrable (fun sample => f x sample * f y sample) μ := by
    refine (((hLp x).const_mul (r x)).integrable_mul ((hLp y).const_mul (r y))).congr ?_
    exact Filter.Eventually.of_forall fun _ => rfl
  have hpair (x y : E3) : (∫ sample, f x sample * f y sample ∂μ) = r x * r y * noiseGamma D L i (x - y) := by
    simp only [f, mul_mul_mul_comm, integral_const_mul, Z, μ, normalizedNzFull_covariance]
  calc
    0 ≤ ∫ sample, ∑ x ∈ S, ∑ y ∈ S, f x sample * f y sample ∂μ := by
      refine integral_nonneg fun sample => ?_
      calc
        0 ≤ (∑ x ∈ S, f x sample) ^ 2 := sq_nonneg _
        _ = _ := by rw [pow_two, sum_mul]; simp only [mul_sum]
    _ = _ := by
      rw [integral_finsetSum S (fun x _ => integrable_finsetSum S fun y _ => hI x y)]
      refine sum_congr rfl fun x _ => ?_
      rw [integral_finsetSum S (fun y _ => hI x y)]
      exact sum_congr rfl fun y _ => hpair x y

theorem euclideanLength_le_sup (x : E3) : BMS.euclideanLength x ≤ (7 / 4 : ℝ) * ‖x‖ := by
  have hsum : (∑ i : Fin 3, ‖x i‖ ^ 2) ≤ 3 * ‖x‖ ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin 3, ‖x‖ ^ 2 := sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) 2
      _ = _ := by simp [mul_comm]
  have h0 : 0 ≤ ∑ i : Fin 3, ‖x i‖ ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).1
  change ‖(WithLp.toLp 2 x : R3)‖ ^ 2 ≤ _
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt h0]
  nlinarith [sq_nonneg ‖x‖]

/-- C1 range bound in the Euclidean coordinates of the BMS interface. -/
theorem noiseGamma_euclidean_support (D : CD) {L : ℕ} (hL : 3 ≤ L) (i : ℕ) {z : E3}
    (hz : (L : ℝ) ≤ BMS.euclideanLength z) : noiseGamma D L i z = 0 := by
  let r := (L : ℝ) ^ i
  have hL₀ : 0 < L := by omega
  have hLr : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hr : 1 ≤ r := one_le_pow₀ (show (1 : ℝ) ≤ L by linarith)
  have hrp : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hz' := mul_le_mul_of_nonneg_left (hz.trans (euclideanLength_le_sup z)) hrp.le
  have hrL : (3 : ℝ) ≤ r * L := hLr.trans (le_mul_of_one_le_left (by linarith) hr)
  change r ^ (2 * D.Δ) * (∫ τ in CD.Tl L i, ∫ y : E3,
    (D.S τ : E3 → ℝ) (r • z - y) * (D.S τ : E3 → ℝ) (-y)) = 0
  rw [show (∫ τ in CD.Tl L i, ∫ y : E3,
    (D.S τ : E3 → ℝ) (r • z - y) * (D.S τ : E3 → ℝ) (-y)) = 0 from ?_, mul_zero]
  calc
    _ = ∫ _τ in CD.Tl L i, (0 : ℝ) := by
      refine setIntegral_congr_fun (CD.Tl_meas i) fun τ hτ => ?_
      rw [← integral_zero (α := E3) (G := ℝ)]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun y => ?_
      by_contra hn
      have hτp := CD.Tl_pos hL₀ hτ
      have hτb : τ ≤ r * L := by simpa only [r, pow_succ] using CD.Tl_le hL₀ hτ
      have hy₁ : ‖r • z - y‖ ≤ τ / 4 + 1 / 16 := le_of_not_gt fun h =>
        hn (mul_eq_zero.mpr (Or.inl (D.S_supp hτp h [])))
      have hy₂ : ‖-y‖ ≤ τ / 4 + 1 / 16 := le_of_not_gt fun h =>
        hn (mul_eq_zero.mpr (Or.inr (D.S_supp hτp h [])))
      have ht := norm_sub_le (r • z - y) (-y)
      rw [sub_neg_eq_add, sub_add_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos hrp] at ht
      linarith
    _ = _ := integral_zero ℝ ℝ

/-- The covariance with the origin only uses the origin's finite family of cells. -/
theorem noiseGamma_eq_kernelSum (D : CD) (P : CPar) {L : ℕ} (hL : Odd L) (h180 : 180 ≤ L) (i : ℕ) (z : E3) :
    let A := (Nz D P hL h180 i).nr (pointBlock i 0)
    let r := (L : ℝ) ^ i
    noiseGamma D L i z = r ^ (2 * D.Δ) *
      ∑ a ∈ A, ⟪(D.ker hL.pos ⟨i, a⟩).k 0, (D.ker hL.pos ⟨i, a⟩).k (r • z)⟫_ℝ := by
  let A : Finset Pos := (Nz D P hL h180 i).nr (pointBlock i 0)
  let r := (L : ℝ) ^ i
  have h := selectedNz_kernel_inner D P hL h180 (i := i) rfl (mem_cb_pointBlock i 0) z A subset_rfl
  dsimp only at h
  simp only [smul_zero, zero_sub] at h
  calc
    noiseGamma D L i z = r ^ (2 * D.Δ) *
        ∫ τ in CD.Tl L i, ∫ y : E3, (D.S τ : E3 → ℝ) (-y) * (D.S τ : E3 → ℝ) (r • z - y) := by
      unfold noiseGamma
      apply congrArg (r ^ (2 * D.Δ) * ·)
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun τ => ?_
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => mul_comm _ _
    _ = _ := congrArg (r ^ (2 * D.Δ) * ·) h.symm

/-- Pairing with the cells at the origin gives a smooth representative of the whole shell. -/
theorem noiseGamma_contDiff (D : CD) (P : CPar) {L : ℕ} (hL : Odd L) (h180 : 180 ≤ L) (i : ℕ) :
    ContDiff ℝ ∞ (noiseGamma D L i) := by
  rw [funext (noiseGamma_eq_kernelSum D P hL h180 i)]
  refine contDiff_const.mul (ContDiff.sum fun a _ => ?_)
  exact contDiff_const.inner ℝ ((D.ker hL.pos ⟨i, a⟩).smo.comp (contDiff_const_smul _))

/-- The concrete shell as a smooth function. -/
noncomputable def noiseGammaSmooth (D : CD) (P : CPar) {L : ℕ} (hL : Odd L) (h180 : 180 ≤ L) (i : ℕ) : Sm :=
  ⟨noiseGamma D L i, noiseGamma_contDiff D P hL h180 i⟩

/-- The derivative of the normalized shell can be taken on its translated kernel. -/
theorem pw_noiseGammaSmooth (D : CD) (P : CPar) {L : ℕ} (hL : Odd L) (h180 : 180 ≤ L)
    (i : ℕ) (l : List (Fin 3)) (z : E3) :
    let r := (L : ℝ) ^ i
    (pw l (noiseGammaSmooth D P hL h180 i) : E3 → ℝ) z =
      (r ^ (2 * D.Δ) * r ^ l.length) * ∫ τ in CD.Tl L i, ∫ y : E3,
        (D.S τ : E3 → ℝ) (-y) * (pw l (D.S τ) : E3 → ℝ) (r • z - y) := by
  let A : Finset Pos := (Nz D P hL h180 i).nr (pointBlock i 0)
  let r := (L : ℝ) ^ i
  let K (a : Pos) := D.ker hL.pos ⟨i, a⟩
  have heq : noiseGammaSmooth D P hL h180 i =
      r ^ (2 * D.Δ) • ∑ a ∈ A, scl 1 r ((K a).tst ((K a).k 0)) := by
    ext x
    have hx := noiseGamma_eq_kernelSum D P hL h180 i x
    change noiseGamma D L i x = (evl x) (r ^ (2 * D.Δ) • ∑ a ∈ A, scl 1 r ((K a).tst ((K a).k 0)))
    rw [map_smul, map_sum]
    change noiseGamma D L i x = r ^ (2 * D.Δ) *
      ∑ a ∈ A, (scl 1 r ((K a).tst ((K a).k 0)) : E3 → ℝ) x
    simp only [scl_apply, one_mul, one_smul, Kr.tst_apply, K]
    exact hx
  rw [heq, map_smul, map_sum]
  simp_rw [pw_scl, Kr.pw_tst]
  change (evl z) (r ^ (2 * D.Δ) • ∑ a ∈ A,
    scl (1 * r ^ l.length) r (((K a).Dw l).tst ((K a).k 0))) = _
  rw [map_smul, map_sum, smul_eq_mul]
  change r ^ (2 * D.Δ) * (∑ a ∈ A,
    (scl (1 * r ^ l.length) r (((K a).Dw l).tst ((K a).k 0)) : E3 → ℝ) z) = _
  simp only [scl_apply, one_mul, Kr.tst_apply, ← mul_sum, ← mul_assoc]
  have h := selectedNz_kernel_inner_pw D P hL h180 (i := i) rfl (mem_cb_pointBlock i 0) z l A subset_rfl
  dsimp only at h
  simp only [smul_zero, zero_sub] at h
  simpa only [K, r] using congrArg ((r ^ (2 * D.Δ) * r ^ l.length) * ·) h

/-- C3 at the origin, with a constant independent of the layer and scale ratio. -/
theorem noiseGamma_origin_bound (D : CD) {L : ℕ} (hL : 1 ≤ L) (i : ℕ) :
    noiseGamma D L i 0 ≤ D.cK [] + D.cS [] ^ 2 := by
  have hLp : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hk0 : 0 ≤ D.cK [] := by
    unfold CD.cK
    exact div_nonneg (by positivity) (by linarith [D.hΔ'])
  rw [noiseGamma_integral_pair D (by omega : 0 < L)]
  simp only [smul_zero, ← pow_two]
  by_cases hi : i = 0
  · subst i
    simp only [pow_zero, Real.one_rpow, one_mul]
    have hI := (D.kS_mem [] 0).integrable_sq
    have hb := D.kS_sq [] 0
    rw [← ofReal_integral_eq_lintegral_ofReal hI
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)] at hb
    exact (setIntegral_le_integral hI (Filter.Eventually.of_forall fun _ => sq_nonneg _)).trans
      (((ENNReal.ofReal_le_ofReal_iff hk0).1 hb).trans (le_add_of_nonneg_right (sq_nonneg _)))
  · let r := (L : ℝ) ^ i
    have hr : 1 ≤ r := one_le_pow₀ (by exact_mod_cast hL : (1 : ℝ) ≤ L)
    have hrp : 0 < r := pow_pos hLp _
    have hI : Integrable (fun q => D.kT r [] 0 q ^ 2) := (D.kT_mem r [] 0).integrable_sq
    have hb := D.kT_sq [] 0 hr
    simp only [List.length_nil, Nat.cast_zero, add_zero] at hb
    rw [← ofReal_integral_eq_lintegral_ofReal hI
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)] at hb
    have hB := (ENNReal.ofReal_le_ofReal_iff (by positivity :
      0 ≤ D.cS [] ^ 2 * r ^ (-(2 * D.Δ)))).1 hb
    have he : (∫ q in CD.Tl L i ×ˢ (Set.univ : Set E3), D.kS [] 0 q ^ 2) =
        ∫ q in CD.Tl L i ×ˢ (Set.univ : Set E3), D.kT r [] 0 q ^ 2 := by
      refine setIntegral_congr_fun ((CD.Tl_meas i).prod MeasurableSet.univ) fun q hq => ?_
      have hτ := hq.1
      simp only [CD.Tl, if_neg hi] at hτ
      simp [CD.kT, Set.indicator_of_mem (show q ∈ {p : ℝ × E3 | r < p.1} from hτ.1)]
    rw [he]
    calc
      _ ≤ r ^ (2 * D.Δ) * (D.cS [] ^ 2 * r ^ (-(2 * D.Δ))) := mul_le_mul_of_nonneg_left
        ((setIntegral_le_integral hI (Filter.Eventually.of_forall fun _ => sq_nonneg _)).trans hB) (by positivity)
      _ = D.cS [] ^ 2 := by
        rw [mul_left_comm, ← Real.rpow_add hrp, add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ _ := le_add_of_nonneg_left hk0

end ConformalPhi4.Flow.FC
