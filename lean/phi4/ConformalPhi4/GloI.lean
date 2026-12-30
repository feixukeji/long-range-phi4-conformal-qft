/-
引理 15.12：最粗的场的导数对应的向量的分解与各部分的范数。
-/
import ConformalPhi4.GloH

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

namespace CD

lemma nrm_le {f : ℝ × E3 → ℝ} (hf : MemLp f 2 (volume : Measure (ℝ × E3))) {C : ℝ} (hC : 0 ≤ C) (h : ∫⁻ p, ENNReal.ofReal (f p ^ 2) ≤ ENNReal.ofReal C) : ‖hf.toLp‖ ^ 2 ≤ C := by
  have h1 : ‖hf.toLp‖ ^ 2 = ∫ p, f p ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_toLp hf hf]
    exact integral_congr_ae (ae_of_all _ fun p => (sq (f p)).symm)
  rw [h1, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p => sq_nonneg _) (hf.1.pow 2)]
  exact ENNReal.toReal_le_of_le_ofReal hC h

variable (D : CD) (hrad : Rad (D.g : E3 → ℝ)) (hΔ : 4 * D.Δ ≤ 3)

/-- `∫ (1+|x|)^{-3.01}`。 -/
noncomputable def I3 : ℝ := ∫ x : E3, (1 + ‖x‖) ^ (-(301 / 100 : ℝ))

lemma I3_int : Integrable (fun x : E3 => (1 + ‖x‖) ^ (-(301 / 100 : ℝ))) volume := integrable_one_add_norm (by rw [fr3]; norm_num)

lemma I3_nonneg : 0 ≤ I3 := integral_nonneg fun x => by positivity

/-- 换元。 -/
lemma I3_scl {T : ℝ} (hT : 0 < T) (x₀ : E3) : Integrable (fun y : E3 => (1 + T⁻¹ * ‖y - x₀‖) ^ (-(301 / 100 : ℝ))) volume ∧ ∫ y : E3, (1 + T⁻¹ * ‖y - x₀‖) ^ (-(301 / 100 : ℝ)) = T ^ 3 * I3 := by
  have e : ∀ y : E3, (1 + T⁻¹ * ‖y - x₀‖) ^ (-(301 / 100 : ℝ)) = (fun x : E3 => (1 + ‖T⁻¹ • x‖) ^ (-(301 / 100 : ℝ))) (y - x₀) := fun y => by
    simp only [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hT.le)]
  simp only [e]
  refine ⟨((I3_int.comp_smul (inv_ne_zero hT.ne')).comp_sub_right x₀), ?_⟩
  rw [integral_sub_right_eq_self (fun x : E3 => (1 + ‖T⁻¹ • x‖) ^ (-(301 / 100 : ℝ))) x₀, Measure.integral_comp_smul volume (fun x : E3 => (1 + ‖x‖) ^ (-(301 / 100 : ℝ))) T⁻¹, fr3,
    abs_of_pos (by positivity), smul_eq_mul, inv_pow, inv_inv]; rfl

/-- 远处的检验函数的方差。 -/
lemma far_vec {C L t d : ℝ} (hC : 0 ≤ C) (hL : 1 ≤ L) (ht : 1 ≤ t) (hd : t ≤ d) (hΔ : 4 * D.Δ ≤ 3) (hΔ1 : 7 / 10 ≤ D.Δ) {x₀ : E3} {h : Sm} (h1 : ∀ y : E3, |(h : E3 → ℝ) y| ≤ C * t ^ (D.Δ - 3) * qT (L * t) x₀ y)
    (h2 : ∀ y : E3, ‖y - x₀‖ < d / 2 → (h : E3 → ℝ) y = 0) :
    Integrable (h : E3 → ℝ) volume ∧ ∫⁻ p, ENNReal.ofReal (D.Fv (h : E3 → ℝ) p ^ 2) ≤ ENNReal.ofReal (D.cV * C ^ 2 * (64 * L ^ 9 * (I3 + I3 ^ 2)) * (t / d) ^ (438 / 100 : ℝ)) := by
  have ht0 : 0 < t := by linarith
  have hL0 : 0 < L := by linarith
  have hd0 : 0 < d := by linarith
  have hT : 0 < L * t := by positivity
  have hI := I3_nonneg
  set D' := 1 + (L * t)⁻¹ * (d / 2) with hD'
  have hD1 : 1 ≤ D' := by
    have : 0 ≤ (L * t)⁻¹ * (d / 2) := by positivity
    linarith
  obtain ⟨i1, i2⟩ := I3_scl hT x₀
  set u := C * t ^ (D.Δ - 3) with hu
  have hu0 : 0 ≤ u := by positivity
  have a1 : ∀ y : E3, |(h : E3 → ℝ) y| ≤ u * D' ^ (-(149 / 100 : ℝ)) * (1 + (L * t)⁻¹ * ‖y - x₀‖) ^ (-(301 / 100 : ℝ)) := fun y => by
    by_cases hy : ‖y - x₀‖ < d / 2
    · rw [h2 y hy, abs_zero]; positivity
    · rw [not_lt] at hy
      refine (h1 y).trans ?_
      set b := 1 + (L * t)⁻¹ * ‖y - x₀‖ with hb
      have hb1 : D' ≤ b := by rw [hb, hD']; gcongr
      have hb0 : 0 < b := by linarith
      have e : qT (L * t) x₀ y = b ^ (-(149 / 100 : ℝ)) * b ^ (-(301 / 100 : ℝ)) := by
        rw [← Real.rpow_add hb0]; show b ^ (-(9 / 2 : ℝ)) = _; congr 1; norm_num
      rw [e, ← mul_assoc]
      have : b ^ (-(149 / 100 : ℝ)) ≤ D' ^ (-(149 / 100 : ℝ)) := Real.rpow_le_rpow_of_nonpos (by linarith) hb1 (by norm_num)
      gcongr
  have a2 : ∀ y : E3, |(h : E3 → ℝ) y| ≤ u * D' ^ (-(9 / 2 : ℝ)) := fun y => by
    by_cases hy : ‖y - x₀‖ < d / 2
    · rw [h2 y hy, abs_zero]; positivity
    · rw [not_lt] at hy
      refine (h1 y).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) ?_ (by norm_num)) hu0)
      rw [hD']; gcongr
  have hi : Integrable (h : E3 → ℝ) volume := (i1.const_mul (u * D' ^ (-(149 / 100 : ℝ)))).mono' (sm_cont h).aestronglyMeasurable (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact a1 y)
  refine ⟨hi, ?_⟩
  have a3 : ∫ y, |(h : E3 → ℝ) y| ≤ u * D' ^ (-(149 / 100 : ℝ)) * ((L * t) ^ 3 * I3) := by
    rw [← i2, ← integral_const_mul]; exact integral_mono hi.abs (i1.const_mul _) a1
  refine (D.Fv_sq (sm_m h) hi a2 (r := d) (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
  have hG0 : 0 ≤ ∫ y, |(h : E3 → ℝ) y| := integral_nonneg fun _ => abs_nonneg _
  have h3' : 0 < 3 - 2 * D.Δ := by linarith [D.hΔ']
  have hcV : 0 ≤ D.cV := by unfold cV; positivity
  -- 比例
  set s := t / d with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := (div_le_one hd0).2 hd
  have hDs : D'⁻¹ ≤ 2 * L * s := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    have : 2 * L * s * D' = 2 * L * s + 1 := by rw [hD', hs]; field_simp
    rw [this]; have : 0 < 2 * L * s := by positivity
    linarith
  have hDr : ∀ a : ℝ, 0 ≤ a → D' ^ (-a) ≤ (2 * L) ^ a * s ^ a := fun a ha => by
    rw [Real.rpow_neg (by linarith), ← Real.inv_rpow (by linarith), ← Real.mul_rpow (by positivity) hs0.le]
    exact Real.rpow_le_rpow (by positivity) hDs ha
  have hd' : d = t * s⁻¹ := by rw [hs]; field_simp
  have hu2 : u ^ 2 = C ^ 2 * t ^ (2 * D.Δ - 6) := by
    rw [hu, mul_pow, ← Real.rpow_natCast (t ^ (D.Δ - 3)) 2, ← Real.rpow_mul ht0.le]; congr 2; push_cast; ring
  have h2L : 1 ≤ 2 * L := by linarith
  have pwL : ∀ a : ℝ, 0 ≤ a → a ≤ 6 → (2 * L) ^ a ≤ 64 * L ^ 6 := fun a _ ha6 => by
    refine (Real.rpow_le_rpow_of_exponent_le h2L ha6).trans (le_of_eq ?_)
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow]; norm_num
  set G := ∫ y, |(h : E3 → ℝ) y| with hG
  set G' := u * D' ^ (-(149 / 100 : ℝ)) * ((L * t) ^ 3 * I3) with hG'
  have hD0 : 0 < D' := by linarith
  have hds : ∀ a : ℝ, d ^ a = t ^ a * s ^ (-a) := fun a => by rw [hd', Real.mul_rpow ht0.le (by positivity), Real.inv_rpow hs0.le, ← Real.rpow_neg hs0.le]
  have ht3 : t ^ 3 = t ^ (3 : ℝ) := by norm_cast
  have ht6 : t ^ 6 = t ^ (6 : ℝ) := by norm_cast
  have T1 : d ^ (3 - 2 * D.Δ) * (u * D' ^ (-(9 / 2 : ℝ))) * G' ≤ C ^ 2 * (64 * L ^ 9 * I3) * s ^ (438 / 100 : ℝ) := by
    have e1 : d ^ (3 - 2 * D.Δ) * (u * D' ^ (-(9 / 2 : ℝ))) * G' = C ^ 2 * L ^ 3 * I3 * (t ^ (2 * D.Δ - 6) * t ^ (3 - 2 * D.Δ) * t ^ (3 : ℝ)) * s ^ (-(3 - 2 * D.Δ)) * (D' ^ (-(9 / 2 : ℝ)) * D' ^ (-(149 / 100 : ℝ))) := by
      rw [hG', hds, ← ht3]
      calc _ = u ^ 2 * (L ^ 3 * I3 * (t ^ (3 - 2 * D.Δ) * t ^ 3) * s ^ (-(3 - 2 * D.Δ)) * (D' ^ (-(9 / 2 : ℝ)) * D' ^ (-(149 / 100 : ℝ)))) := by ring
        _ = _ := by rw [hu2]; ring
    have e2 : t ^ (2 * D.Δ - 6) * t ^ (3 - 2 * D.Δ) * t ^ (3 : ℝ) = 1 := by rw [← Real.rpow_add ht0, ← Real.rpow_add ht0, ← Real.rpow_zero t]; congr 1; ring
    rw [e1, e2, mul_one, ← Real.rpow_add hD0, show -(9 / 2 : ℝ) + -(149 / 100) = -(599 / 100) by norm_num]
    have e3 := (hDr (599 / 100) (by norm_num)).trans (mul_le_mul_of_nonneg_right (pwL (599 / 100) (by norm_num) (by norm_num)) (by positivity))
    have e4 : s ^ (-(3 - 2 * D.Δ)) * s ^ (599 / 100 : ℝ) ≤ s ^ (438 / 100 : ℝ) := by
      rw [← Real.rpow_add hs0]; exact Real.rpow_le_rpow_of_exponent_ge hs0 hs1 (by linarith)
    calc _ ≤ C ^ 2 * L ^ 3 * I3 * s ^ (-(3 - 2 * D.Δ)) * (64 * L ^ 6 * s ^ (599 / 100 : ℝ)) := mul_le_mul_of_nonneg_left e3 (by positivity)
      _ = C ^ 2 * (64 * L ^ 9 * I3) * (s ^ (-(3 - 2 * D.Δ)) * s ^ (599 / 100 : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left e4 (by positivity)
  have T2 : d ^ (-(2 * D.Δ)) * G' ^ 2 ≤ C ^ 2 * (64 * L ^ 9 * I3 ^ 2) * s ^ (438 / 100 : ℝ) := by
    have e1 : d ^ (-(2 * D.Δ)) * G' ^ 2 = C ^ 2 * L ^ 6 * I3 ^ 2 * (t ^ (2 * D.Δ - 6) * t ^ (-(2 * D.Δ)) * t ^ (6 : ℝ)) * s ^ (-(-(2 * D.Δ))) * (D' ^ (-(149 / 100 : ℝ)) * D' ^ (-(149 / 100 : ℝ))) := by
      rw [hG', hds, ← ht6]
      calc _ = u ^ 2 * (L ^ 6 * I3 ^ 2 * (t ^ (-(2 * D.Δ)) * t ^ 6) * s ^ (-(-(2 * D.Δ))) * (D' ^ (-(149 / 100 : ℝ)) * D' ^ (-(149 / 100 : ℝ)))) := by ring
        _ = _ := by rw [hu2]; ring
    have e2 : t ^ (2 * D.Δ - 6) * t ^ (-(2 * D.Δ)) * t ^ (6 : ℝ) = 1 := by rw [← Real.rpow_add ht0, ← Real.rpow_add ht0, ← Real.rpow_zero t]; congr 1; ring
    rw [e1, e2, mul_one, ← Real.rpow_add hD0, show -(149 / 100 : ℝ) + -(149 / 100) = -(298 / 100) by norm_num, neg_neg]
    have e5 : (2 * L) ^ (298 / 100 : ℝ) ≤ 64 * L ^ 3 := by
      refine (Real.rpow_le_rpow_of_exponent_le h2L (show (298 / 100 : ℝ) ≤ 3 by norm_num)).trans ?_
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have e3 := (hDr (298 / 100) (by norm_num)).trans (mul_le_mul_of_nonneg_right e5 (by positivity))
    have e4 : s ^ (2 * D.Δ) * s ^ (298 / 100 : ℝ) ≤ s ^ (438 / 100 : ℝ) := by
      rw [← Real.rpow_add hs0]; exact Real.rpow_le_rpow_of_exponent_ge hs0 hs1 (by linarith)
    calc _ ≤ C ^ 2 * L ^ 6 * I3 ^ 2 * s ^ (2 * D.Δ) * (64 * L ^ 3 * s ^ (298 / 100 : ℝ)) := mul_le_mul_of_nonneg_left e3 (by positivity)
      _ = C ^ 2 * (64 * L ^ 9 * I3 ^ 2) * (s ^ (2 * D.Δ) * s ^ (298 / 100 : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left e4 (by positivity)
  have T1' : d ^ (3 - 2 * D.Δ) * (u * D' ^ (-(9 / 2 : ℝ))) * G ≤ d ^ (3 - 2 * D.Δ) * (u * D' ^ (-(9 / 2 : ℝ))) * G' := mul_le_mul_of_nonneg_left a3 (by positivity)
  have T2' : d ^ (-(2 * D.Δ)) * G ^ 2 ≤ d ^ (-(2 * D.Δ)) * G' ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hG0 a3 2) (by positivity)
  calc _ ≤ D.cV * (C ^ 2 * (64 * L ^ 9 * I3) * s ^ (438 / 100 : ℝ) + C ^ 2 * (64 * L ^ 9 * I3 ^ 2) * s ^ (438 / 100 : ℝ)) := mul_le_mul_of_nonneg_left (add_le_add (T1'.trans T1) (T2'.trans T2)) hcV
    _ = _ := by ring

/-- 近处的检验函数的方差。 -/
lemma near_vec {C t : ℝ} (hC : 0 ≤ C) (ht : 1 ≤ t) {x₀ : E3} {g : Sm} (hg : Cs g) (h1 : ∀ y : E3, |(g : E3 → ℝ) y| ≤ C * t ^ (D.Δ - 3) * vp t x₀ y) :
    ‖D.Fs hg‖ ^ 2 ≤ D.cV * C ^ 2 * (I4 + I4 ^ 2) := by
  have ht0 : 0 < t := by linarith
  have hI := I4_nonneg
  have h3 : 0 < 3 - 2 * D.Δ := by linarith [D.hΔ']
  have hcV : 0 ≤ D.cV := by unfold cV; positivity
  have a1 : ∀ y : E3, |(g : E3 → ℝ) y| ≤ C * t ^ (D.Δ - 3) := fun y => (h1 y).trans (mul_le_of_le_one_right (by positivity) (vp_le ht0 x₀ y))
  have hi := sm_i hg
  have a3 : ∫ y, |(g : E3 → ℝ) y| ≤ C * t ^ D.Δ * I4 := by
    refine (integral_mono hi.abs ((vp_int ht0 x₀).const_mul _) h1).trans (le_of_eq ?_)
    rw [integral_const_mul, vp_val ht0]
    have e : t ^ (D.Δ - 3) * t ^ 3 = t ^ D.Δ := by rw [← Real.rpow_natCast t 3, ← Real.rpow_add ht0]; congr 1; push_cast; ring
    rw [← e]; ring
  refine nrm_le (D.Fv_mem (sm_m g) hi) (by positivity) ((D.Fv_sq (sm_m g) hi a1 (r := t) ht).trans (ENNReal.ofReal_le_ofReal ?_))
  have hG0 : 0 ≤ ∫ y, |(g : E3 → ℝ) y| := integral_nonneg fun _ => abs_nonneg _
  have T1 : t ^ (3 - 2 * D.Δ) * (C * t ^ (D.Δ - 3)) * (∫ y, |(g : E3 → ℝ) y|) ≤ C ^ 2 * I4 := by
    refine (mul_le_mul_of_nonneg_left a3 (by positivity)).trans (le_of_eq ?_)
    have e : t ^ (3 - 2 * D.Δ) * t ^ (D.Δ - 3) * t ^ D.Δ = 1 := by rw [← Real.rpow_add ht0, ← Real.rpow_add ht0, ← Real.rpow_zero t]; congr 1; ring
    calc _ = C ^ 2 * I4 * (t ^ (3 - 2 * D.Δ) * t ^ (D.Δ - 3) * t ^ D.Δ) := by ring
      _ = _ := by rw [e, mul_one]
  have T2 : t ^ (-(2 * D.Δ)) * (∫ y, |(g : E3 → ℝ) y|) ^ 2 ≤ C ^ 2 * I4 ^ 2 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hG0 a3 2) (by positivity)).trans (le_of_eq ?_)
    have e : t ^ (-(2 * D.Δ)) * (t ^ D.Δ * t ^ D.Δ) = 1 := by rw [← Real.rpow_add ht0, ← Real.rpow_add ht0, ← Real.rpow_zero t]; congr 1; ring
    calc _ = C ^ 2 * I4 ^ 2 * (t ^ (-(2 * D.Δ)) * (t ^ D.Δ * t ^ D.Δ)) := by ring
      _ = _ := by rw [e, mul_one]
  calc _ ≤ D.cV * (C ^ 2 * I4 + C ^ 2 * I4 ^ 2) := mul_le_mul_of_nonneg_left (add_le_add T1 T2) hcV
    _ = _ := by ring

end CD

end FC

end Flow

end ConformalPhi4
