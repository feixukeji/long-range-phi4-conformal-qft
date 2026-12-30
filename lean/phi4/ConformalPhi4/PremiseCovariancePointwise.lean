import ConformalPhi4.PremiseCovarianceMass

/-! Uniform pointwise bounds for differentiated covariance shells. -/

open MeasureTheory Set

namespace ConformalPhi4.Flow.FC

private theorem shell_pointwise_pair (D : CD) (l : List (Fin 3)) {τ : ℝ} (hτ : 0 < τ) (z : E3) :
    |(∫ y : E3, (D.S τ : E3 → ℝ) (-y) * (pw l (D.S τ) : E3 → ℝ) (z - y))| ≤
      D.cS [] * D.cS l * (if τ ≤ 1 then τ ^ (2 - 2 * D.Δ) else τ ^ (-(2 * D.Δ + l.length + 1))) := by
  let B := if τ ≤ 1 then D.cS l * τ ^ (1 - D.Δ) else D.cS l * τ ^ (-(D.Δ + 2 + l.length))
  have hB (y : E3) : |(pw l (D.S τ) : E3 → ℝ) y| ≤ B := by
    unfold B
    split_ifs
    · exact D.S_small l hτ y
    · exact D.S_big l hτ y
  have hI : Integrable (fun y : E3 => (D.S τ : E3 → ℝ) (-y) * (pw l (D.S τ) : E3 → ℝ) (z - y)) := by
    apply Cov141.cs_int (((sm_cont (D.S τ)).comp continuous_neg).mul
      ((sm_cont (pw l (D.S τ))).comp (continuous_const.sub continuous_id)))
    intro y hy
    have h := D.S_supp hτ (show τ / 4 + 1 / 16 < ‖-y‖ by simpa only [norm_neg] using hy) []
    simp [pw_nil] at h
    change (D.S τ : E3 → ℝ) (-y) * (pw l (D.S τ) : E3 → ℝ) (z - y) = 0
    rw [h, zero_mul]
  have hS : Integrable (fun y : E3 => |(D.S τ : E3 → ℝ) (-y)|) :=
    (Measure.measurePreserving_neg volume).integrable_comp_emb measurableEmbedding_neg |>.2
      (shell_abs_integrable D [] hτ)
  calc
    _ ≤ ∫ y : E3, |(D.S τ : E3 → ℝ) (-y) * (pw l (D.S τ) : E3 → ℝ) (z - y)| :=
      by simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun y : E3 => (D.S τ : E3 → ℝ) (-y) * (pw l (D.S τ) : E3 → ℝ) (z - y))
    _ ≤ ∫ y : E3, |(D.S τ : E3 → ℝ) (-y)| * B := by
      refine integral_mono hI.abs (hS.mul_const _) fun y => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hB (z - y)) (abs_nonneg _)
    _ ≤ (D.cS [] * τ ^ (1 - D.Δ)) * B := by
      rw [integral_mul_const, integral_neg_eq_self (fun y => |(D.S τ : E3 → ℝ) y|) volume]
      apply mul_le_mul_of_nonneg_right _ (by
        unfold B
        split_ifs <;> exact mul_nonneg (D.cS_nonneg l) (Real.rpow_nonneg hτ.le _))
      simpa [pw_nil] using shell_abs_mass D [] hτ
    _ = _ := by
      unfold B
      split_ifs <;> rw [mul_mul_mul_comm, ← Real.rpow_add hτ] <;> congr 2 <;> ring

private theorem noiseGamma_pw_profile (D : CD) (P : CPar) {L : ℕ} (hL : Odd L) (h180 : 180 ≤ L)
    (i : ℕ) (l : List (Fin 3)) (z : E3) (m : ℝ → ℝ) (hm : IntegrableOn m (CD.Tl L i))
    (hbound : ∀ τ ∈ CD.Tl L i,
      |(∫ y : E3, (D.S τ : E3 → ℝ) (-y) * (pw l (D.S τ) : E3 → ℝ) (((L : ℝ) ^ i) • z - y))| ≤ m τ) :
    let r := (L : ℝ) ^ i
    |(pw l (noiseGammaSmooth D P hL h180 i) : E3 → ℝ) z| ≤
      (r ^ (2 * D.Δ) * r ^ l.length) * ∫ τ in CD.Tl L i, m τ := by
  let r := (L : ℝ) ^ i
  let f : ℝ × E3 → ℝ := fun q => D.kS [] 0 q * D.kS l (r • z) q
  have hI : IntegrableOn f (CD.Tl L i ×ˢ (univ : Set E3)) :=
    ((D.kS_mem [] 0).integrable_mul (D.kS_mem l (r • z))).integrableOn
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hI
  have heq : (∫ τ in CD.Tl L i, ∫ y : E3, f (τ, y)) =
      ∫ τ in CD.Tl L i, ∫ y : E3, (D.S τ : E3 → ℝ) (-y) * (pw l (D.S τ) : E3 → ℝ) (r • z - y) := by
    refine setIntegral_congr_fun (CD.Tl_meas i) fun τ hτ => ?_
    simp [f, CD.kS, CD.Tl_pos hL.pos hτ]
  have hr : 0 < r := pow_pos (by exact_mod_cast hL.pos) _
  rw [pw_noiseGammaSmooth, abs_mul, abs_of_nonneg (by positivity : 0 ≤ r ^ (2 * D.Δ) * r ^ l.length), ← heq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hI.integral_prod_left.abs hm ?_)
  filter_upwards [ae_restrict_mem (CD.Tl_meas i)] with τ hτ
  simpa only [Real.norm_eq_abs, f, CD.kS, if_pos (CD.Tl_pos hL.pos hτ), pw_nil, zero_sub, r] using hbound τ hτ

/-- A bound for every normalized-shell derivative, uniform in the step and the scale ratio. -/
theorem noiseGamma_pw_sup (D : CD) (P : CPar) {L : ℕ} (hL : Odd L) (h180 : 180 ≤ L)
    (hΔ₁ : (7 / 10 : ℝ) ≤ D.Δ) (hΔ₂ : D.Δ ≤ 3 / 4) (i : ℕ) (l : List (Fin 3)) (z : E3) :
    |(pw l (noiseGammaSmooth D P hL h180 i) : E3 → ℝ) z| ≤ 2 * (D.cS [] * D.cS l) := by
  let r := (L : ℝ) ^ i
  let p := 2 * D.Δ
  let n : ℝ := l.length
  let b := D.cS [] * D.cS l
  have hb : 0 ≤ b := mul_nonneg (D.cS_nonneg _) (D.cS_nonneg _)
  have hp : (0 : ℝ) < L := by exact_mod_cast hL.pos
  have hr : 0 < r := pow_pos hp _
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have hk₁ : 1 ≤ 3 - p := by dsimp [p]; linarith
  have hk₂ : 1 ≤ p + n := by dsimp [p]; linarith
  have hk₁p : 0 < 3 - p := lt_of_lt_of_le zero_lt_one hk₁
  have hk₂p : 0 < p + n := lt_of_lt_of_le zero_lt_one hk₂
  have htail (a : ℝ) (ha : 0 < a) :
      (∫ τ in Ioi a, b * τ ^ (-(p + n + 1))) = b * (a ^ (-(p + n)) / (p + n)) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) ha,
      show -(p + n + 1) + 1 = -(p + n) by ring]
    rw [neg_div_neg_eq]
  have htailI (a : ℝ) (ha : 0 < a) : IntegrableOn (fun τ : ℝ => b * τ ^ (-(p + n + 1))) (Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) ha).const_mul b
  by_cases hi : i = 0
  · let u := (Ioc (0 : ℝ) 1).indicator (fun τ : ℝ => b * τ ^ (2 - p))
    let v := (Ioi (1 : ℝ)).indicator (fun τ : ℝ => b * τ ^ (-(p + n + 1)))
    let m := u + v
    have hsmall : IntegrableOn (fun τ : ℝ => b * τ ^ (2 - p)) (Ioc 0 1) := by
      have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := 2 - p) (by linarith)
      exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 h)).const_mul _
    have hu : Integrable u := (integrable_indicator_iff measurableSet_Ioc).2 hsmall
    have hv : Integrable v := (integrable_indicator_iff measurableSet_Ioi).2 (htailI 1 one_pos)
    have hm : Integrable m := hu.add hv
    have hm0 (τ : ℝ) : 0 ≤ m τ := by
      change 0 ≤ u τ + v τ
      unfold u v
      exact add_nonneg
        (indicator_nonneg (fun y (hy : y ∈ Ioc (0 : ℝ) 1) => mul_nonneg hb (Real.rpow_nonneg hy.1.le _)) τ)
        (indicator_nonneg (fun y (hy : y ∈ Ioi (1 : ℝ)) =>
          mul_nonneg hb (Real.rpow_nonneg (zero_le_one.trans hy.le) _)) τ)
    have hbound (τ : ℝ) (hτ : τ ∈ CD.Tl L i) :
        |(∫ y : E3, (D.S τ : E3 → ℝ) (-y) * (pw l (D.S τ) : E3 → ℝ) (r • z - y))| ≤ m τ := by
      have h := shell_pointwise_pair D l (CD.Tl_pos hL.pos hτ) (r • z)
      change _ ≤ u τ + v τ
      by_cases hle : τ ≤ 1
      · simp only [u, v, indicator_of_mem (show τ ∈ Ioc (0 : ℝ) 1 from ⟨CD.Tl_pos hL.pos hτ, hle⟩),
          indicator_of_notMem (show τ ∉ Ioi (1 : ℝ) from not_lt.mpr hle), add_zero]
        simpa only [if_pos hle, p, b] using h
      · simp only [u, v, indicator_of_notMem (show τ ∉ Ioc (0 : ℝ) 1 from fun h => hle h.2),
          indicator_of_mem (show τ ∈ Ioi (1 : ℝ) from lt_of_not_ge hle), zero_add]
        simpa only [if_neg hle, p, n, b] using h
    have h := noiseGamma_pw_profile D P hL h180 i l z m hm.integrableOn hbound
    simp only [hi, pow_zero, Real.one_rpow, one_pow, mul_one, one_mul] at h
    rw [← hi] at h
    refine h.trans ((setIntegral_le_integral hm (Filter.Eventually.of_forall hm0)).trans ?_)
    change (∫ τ, u τ + v τ) ≤ 2 * b
    rw [integral_add hu hv]
    simp only [u, v, integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioi, htail 1 one_pos,
      Real.one_rpow]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith)),
      show 2 - p + 1 = 3 - p by ring, Real.one_rpow, Real.zero_rpow hk₁p.ne', sub_zero]
    have hb₁ : 1 / (3 - p) ≤ 1 := (div_le_one hk₁p).2 hk₁
    have hb₂ : 1 / (p + n) ≤ 1 := (div_le_one hk₂p).2 hk₂
    nlinarith [mul_le_mul_of_nonneg_left hb₁ hb, mul_le_mul_of_nonneg_left hb₂ hb]
  · let m (τ : ℝ) := b * τ ^ (-(p + n + 1))
    have hr1 : 1 ≤ r := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L))
    have hsub : CD.Tl L i ⊆ Ioi r := fun τ hτ => by
      simp only [CD.Tl, if_neg hi] at hτ
      exact hτ.1
    have hbound (τ : ℝ) (hτ : τ ∈ CD.Tl L i) :
        |(∫ y : E3, (D.S τ : E3 → ℝ) (-y) * (pw l (D.S τ) : E3 → ℝ) (r • z - y))| ≤ m τ := by
      have hlarge : ¬ τ ≤ 1 := not_le_of_gt (hr1.trans_lt (hsub hτ))
      simpa only [if_neg hlarge, p, n, b, m] using shell_pointwise_pair D l (CD.Tl_pos hL.pos hτ) (r • z)
    refine (noiseGamma_pw_profile D P hL h180 i l z m ((htailI r hr).mono_set hsub) hbound).trans ?_
    change (r ^ p * r ^ l.length) * ∫ τ in CD.Tl L i, m τ ≤ 2 * b
    have hle := setIntegral_mono_set (htailI r hr) ((ae_restrict_mem measurableSet_Ioi).mono fun τ hτ => by
      have hτp : 0 < τ := hr.trans hτ
      change 0 ≤ m τ
      unfold m
      positivity) (Filter.Eventually.of_forall fun τ hτ => hsub hτ)
    refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans ?_
    rw [htail r hr, ← Real.rpow_natCast, ← Real.rpow_add hr]
    change r ^ (p + n) * (b * (r ^ (-(p + n)) / (p + n))) ≤ 2 * b
    rw [show r ^ (p + n) * (b * (r ^ (-(p + n)) / (p + n))) =
      (r ^ (p + n) * r ^ (-(p + n))) * (b / (p + n)) by ring,
      ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, one_mul]
    exact (div_le_self hb hk₂).trans (by linarith)


/-- The support in the scale variable yields the C5 power law. -/
theorem noiseGamma_decay_sup (D : CD) (P : CPar) {L : ℕ} (hL : Odd L) (h180 : 180 ≤ L)
    (hΔ₁ : (7 / 10 : ℝ) ≤ D.Δ) (hΔ₂ : D.Δ ≤ 3 / 4) (i : ℕ) {z : E3} (hz : z ≠ 0) :
    |noiseGamma D L i z| ≤ (2 * D.cS [] ^ 2) * ‖z‖ ^ (-(2 * D.Δ)) := by
  let r := (L : ℝ) ^ i
  let p := 2 * D.Δ
  let b := D.cS [] ^ 2
  have hb : 0 ≤ b := sq_nonneg _
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hr : 1 ≤ r := one_le_pow₀ hLr
  have hrp : 0 < r := zero_lt_one.trans_le hr
  have hp : 1 ≤ p := by dsimp [p]; linarith
  have hpp : 0 < p := zero_lt_one.trans_le hp
  have hz0 := norm_pos_iff.2 hz
  by_cases hz1 : 1 ≤ ‖z‖
  · let a := r * ‖z‖
    let m := (Ioi a).indicator (fun τ => b * τ ^ (-p - 1))
    have ha1 : 1 ≤ a := one_le_mul_of_one_le_of_one_le hr hz1
    have ha : 0 < a := zero_lt_one.trans_le ha1
    have hI : IntegrableOn (fun τ : ℝ => b * τ ^ (-p - 1)) (Ioi a) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) ha).const_mul b
    have hm : Integrable m := (integrable_indicator_iff measurableSet_Ioi).2 hI
    have hm0 (τ : ℝ) : 0 ≤ m τ := indicator_nonneg
      (fun y (hy : y ∈ Ioi a) => mul_nonneg hb (Real.rpow_nonneg (ha.le.trans hy.le) _)) τ
    have hbound (τ : ℝ) (hτ : τ ∈ CD.Tl L i) :
        |(∫ y : E3, (D.S τ : E3 → ℝ) (-y) * (pw [] (D.S τ) : E3 → ℝ) (r • z - y))| ≤ m τ := by
      have hτp := CD.Tl_pos hL.pos hτ
      by_cases hlarge : a < τ
      · have h1 : ¬ τ ≤ 1 := not_le_of_gt (ha1.trans_lt hlarge)
        rw [show m τ = b * τ ^ (-p - 1) from indicator_of_mem hlarge _]
        simpa only [if_neg h1, List.length_nil, Nat.cast_zero, add_zero, ← sub_eq_add_neg, neg_add,
          p, b, pow_two] using shell_pointwise_pair D [] hτp (r • z)
      · have ht : τ / 2 + 1 / 8 < a := by linarith [not_lt.mp hlarge, ha1]
        have hzero : ∀ y : E3, (D.S τ : E3 → ℝ) (-y) * (pw [] (D.S τ) : E3 → ℝ) (r • z - y) = 0 := by
          intro y
          by_contra hn
          have h₁ : ‖-y‖ ≤ τ / 4 + 1 / 16 := le_of_not_gt fun h => hn
            (mul_eq_zero.mpr (Or.inl (D.S_supp hτp h [])))
          have h₂ : ‖r • z - y‖ ≤ τ / 4 + 1 / 16 := le_of_not_gt fun h => hn
            (mul_eq_zero.mpr (Or.inr (D.S_supp hτp h [])))
          have hT := norm_sub_le (r • z - y) (-y)
          rw [sub_neg_eq_add, sub_add_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos hrp] at hT
          exact (not_lt_of_ge (le_trans hT (by linarith))) ht
        have hz' : (∫ y : E3, (D.S τ : E3 → ℝ) (-y) * (pw [] (D.S τ) : E3 → ℝ) (r • z - y)) = 0 :=
          (integral_congr_ae (Filter.Eventually.of_forall hzero)).trans (integral_zero E3 ℝ)
        simp only [hz', abs_zero, m, indicator_of_notMem (show τ ∉ Ioi a from hlarge), le_refl]
    have h := noiseGamma_pw_profile D P hL h180 i [] z m hm.integrableOn hbound
    simp only [pw_nil, noiseGammaSmooth, List.length_nil, pow_zero, mul_one] at h
    have hbI : (∫ τ in CD.Tl L i, m τ) ≤ ∫ τ, m τ := setIntegral_le_integral hm (Filter.Eventually.of_forall hm0)
    refine h.trans ((mul_le_mul_of_nonneg_left hbI (Real.rpow_nonneg hrp.le p)).trans ?_)
    unfold m
    rw [integral_indicator measurableSet_Ioi, integral_const_mul,
      integral_Ioi_rpow_of_lt (by linarith) ha, show -p - 1 + 1 = -p by ring, neg_div_neg_eq,
      Real.mul_rpow hrp.le hz0.le]
    rw [show r ^ p * (b * (r ^ (-p) * ‖z‖ ^ (-p) / p)) =
        (r ^ p * r ^ (-p)) * (b / p * ‖z‖ ^ (-p)) by ring,
      ← Real.rpow_add hrp, add_neg_cancel, Real.rpow_zero, one_mul]
    exact mul_le_mul_of_nonneg_right ((div_le_self hb hp).trans (by linarith)) (by positivity)
  · have h := noiseGamma_pw_sup D P hL h180 hΔ₁ hΔ₂ i [] z
    simp only [pw_nil, noiseGammaSmooth, ← pow_two] at h
    exact h.trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hz0 (not_le.mp hz1).le (by linarith)))


/-- C5 in Euclidean coordinates. The bound holds at every point away from the origin. -/
theorem noiseGamma_scaled_decay (D : CD) (P : CPar) {L : ℕ} (hL : Odd L) (h180 : 180 ≤ L)
    (hΔ₁ : (7 / 10 : ℝ) ≤ D.Δ) (hΔ₂ : D.Δ ≤ 3 / 4) (i : ℕ) {x : E3} (hx : x ≠ 0) :
    |(L : ℝ) ^ (2 * D.Δ) * noiseGamma D L i ((L : ℝ) • x)| ≤
      (8 * D.cS [] ^ 2) * BMS.euclideanLength x ^ (-(2 * D.Δ)) := by
  let p := 2 * D.Δ
  let q := BMS.euclideanLength x
  have hp : 0 ≤ p := by dsimp [p]; linarith
  have hp2 : p ≤ 2 := by dsimp [p]; linarith
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL.pos
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hq : 0 < q := norm_pos_iff.2 (fun h => hx (congrArg (WithLp.ofLp : R3 → E3) h))
  have hqle : (4 / 7 : ℝ) * q ≤ ‖x‖ := by linarith [euclideanLength_le_sup x]
  have hscale : (4 / 7 : ℝ) ^ (-p) ≤ 4 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4 / 7), ← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 4 / 7),
      show (4 / 7 : ℝ)⁻¹ = 7 / 4 by norm_num]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp2).trans (by norm_num [Real.rpow_two])
  have hne : (L : ℝ) • x ≠ 0 := smul_ne_zero hLp.ne' hx
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hLp.le _)]
  calc
    _ ≤ (L : ℝ) ^ p * ((2 * D.cS [] ^ 2) * ‖(L : ℝ) • x‖ ^ (-p)) :=
      mul_le_mul_of_nonneg_left (noiseGamma_decay_sup D P hL h180 hΔ₁ hΔ₂ i hne) (by positivity)
    _ = (2 * D.cS [] ^ 2) * ‖x‖ ^ (-p) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hLp, Real.mul_rpow hLp.le hnx.le]
      rw [show (L : ℝ) ^ p * ((2 * D.cS [] ^ 2) * ((L : ℝ) ^ (-p) * ‖x‖ ^ (-p))) =
        ((L : ℝ) ^ p * (L : ℝ) ^ (-p)) * ((2 * D.cS [] ^ 2) * ‖x‖ ^ (-p)) by ring,
        ← Real.rpow_add hLp, add_neg_cancel, Real.rpow_zero, one_mul]
    _ ≤ (2 * D.cS [] ^ 2) * (((4 / 7 : ℝ) * q) ^ (-p)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hqle (neg_nonpos.mpr hp)) (by positivity)
    _ ≤ _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4 / 7) hq.le]
      change _ ≤ (8 * D.cS [] ^ 2) * q ^ (-p)
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale
        (by positivity : 0 ≤ 2 * D.cS [] ^ 2)) (Real.rpow_nonneg hq.le (-p))
      nlinarith

end ConformalPhi4.Flow.FC
