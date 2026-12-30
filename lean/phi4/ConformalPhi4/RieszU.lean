/-
叠加核满足的反演公式：`∫ |y-z|^{-b} (∂^α Δ H)(z) dz = -c ∫_1^∞ τ^{-b-1-|α|} (∂^α u)(y/τ) dτ`。
-/
import ConformalPhi4.RieszT
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal Convolution RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

lemma pd_comm (i j : Fin 3) (f : Sm) : pd i (pd j f) = pd j (pd i f) := by
  ext x
  have h2 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f : E3 → ℝ) x := (sm f).contDiffAt
  have hs : IsSymmSndFDerivAt ℝ (f : E3 → ℝ) x := h2.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)))
  have hd : DifferentiableAt ℝ (fderiv ℝ (f : E3 → ℝ)) x := ((sm f).fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).differentiable (by simp) x
  have key : ∀ i j : Fin 3, (pd i (pd j f) : E3 → ℝ) x = fderiv ℝ (fderiv ℝ (f : E3 → ℝ)) x (Pi.single i 1) (Pi.single j 1) := fun i j => by
    rw [pd_apply]
    have e : (pd j f : E3 → ℝ) = fun y => fderiv ℝ (f : E3 → ℝ) y (Pi.single j 1) := funext fun y => pd_apply j f y
    rw [e]
    have := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single j (1 : ℝ) : E3) x)).fderiv
    rw [this]; simp
  rw [key, key]; exact hs _ _

lemma pd_pw (i : Fin 3) (l : List (Fin 3)) (f : Sm) : pd i (pw l f) = pw l (pd i f) := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [pw_cons, pd_comm, ih, pw_cons]

lemma lap_pw (l : List (Fin 3)) (f : Sm) : lap (pw l f) = pw l (lap f) := by
  rw [lap, lap, map_sum]
  exact Finset.sum_congr rfl fun ν _ => by rw [pd_pw, pd_pw]

lemma lap_Kc {a : ℝ} {κ : Sm} (h : Cs κ) (h0 : 0 ≤ a) (h3 : a < 3) : lap (Kc a κ) = Kc a (lap κ) := by
  have e : lap (Kc a κ) = ∑ ν, Kc a (pd ν (pd ν κ)) := Finset.sum_congr rfl fun ν _ => by rw [pd_Kc h h0 h3, pd_Kc (pd_cpt h ν) h0 h3]
  rw [e]
  ext x
  rw [sum_ap, Kc_apply (lap_cpt h) h0 h3]
  simp only [Kc_apply (pd_cpt (pd_cpt h _) _) h0 h3]
  rw [← integral_finsetSum _ fun ν _ => Kc_int (pd_cpt (pd_cpt h _) _) h0 h3 x]
  exact integral_congr_ae (ae_of_all _ fun z => by simp only [lap_apply, Finset.mul_sum])

section inv

variable {a b : ℝ} (ha : 1 < a) (ha' : a < 3) (hb : 1 < b) (hb' : b < 3) (hab : a + b = 4)

/-- 与 `|·|^{-b}` 卷积的一致界。 -/
lemma conv_bd (hb0 : 0 ≤ b) (hb' : b < 3) {s : ℝ} (hs : 3 < s) : ∃ M : ℝ, 0 ≤ M ∧ ∀ w : E3,
    Integrable (fun z : E3 => eu (w - z) ^ (-b) * (1 + ‖z‖) ^ (-s)) volume ∧ ∫ z : E3, eu (w - z) ^ (-b) * (1 + ‖z‖) ^ (-s) ≤ M := by
  have h1 : Integrable (fun z : E3 => (1 + ‖z‖) ^ (-s)) volume := integrable_one_add_norm (by rw [fr3]; exact_mod_cast hs)
  have h2 : Integrable ((Metric.closedBall (0 : E3) 1).indicator fun z => ‖z‖ ^ (-b)) volume := (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2 (int_near hb' 1)
  have hbd : ∀ w z : E3, eu (w - z) ^ (-b) * (1 + ‖z‖) ^ (-s) ≤ (Metric.closedBall (0 : E3) 1).indicator (fun z => ‖z‖ ^ (-b)) (w - z) + (1 + ‖z‖) ^ (-s) := fun w z => by
    have k0 : 0 ≤ eu (w - z) ^ (-b) := Real.rpow_nonneg (eu_nonneg _) _
    have k1 : (1 + ‖z‖) ^ (-s) ≤ 1 := dec_le_one (by linarith) z
    have k2 : 0 ≤ (1 + ‖z‖) ^ (-s) := by positivity
    by_cases h : w - z ∈ Metric.closedBall (0 : E3) 1
    · rw [indicator_of_mem h]
      calc _ ≤ eu (w - z) ^ (-b) * 1 := mul_le_mul_of_nonneg_left k1 k0
        _ ≤ ‖w - z‖ ^ (-b) := by rw [mul_one]; exact eu_rpow_le hb0 _
        _ ≤ _ := le_add_of_nonneg_right k2
    · rw [indicator_of_notMem h, zero_add]
      refine mul_le_of_le_one_left k2 ((eu_rpow_le hb0 _).trans ?_)
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at h
      exact Real.rpow_le_one_of_one_le_of_nonpos h.le (by linarith)
  have hm : ∀ w : E3, AEStronglyMeasurable (fun z : E3 => eu (w - z) ^ (-b) * (1 + ‖z‖) ^ (-s)) volume := fun w =>
    (((eu_meas _).comp (measurable_const.sub measurable_id)).mul ((measurable_norm.const_add 1).pow_const _)).aestronglyMeasurable
  have hI : ∀ w : E3, Integrable (fun z : E3 => (Metric.closedBall (0 : E3) 1).indicator (fun z => ‖z‖ ^ (-b)) (w - z) + (1 + ‖z‖) ^ (-s)) volume := fun w =>
    (h2.comp_sub_left w).add h1
  have hi : ∀ w : E3, Integrable (fun z : E3 => eu (w - z) ^ (-b) * (1 + ‖z‖) ^ (-s)) volume := fun w =>
    (hI w).mono' (hm w) (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (eu_nonneg _) _) (by positivity))]; exact hbd w z)
  refine ⟨(∫ z, (Metric.closedBall (0 : E3) 1).indicator (fun z => ‖z‖ ^ (-b)) z) + ∫ z : E3, (1 + ‖z‖) ^ (-s),
    add_nonneg (integral_nonneg fun z => indicator_nonneg (fun _ _ => by positivity) _) (integral_nonneg fun z => by positivity), fun w => ⟨hi w, ?_⟩⟩
  refine (integral_mono (hi w) (hI w) (hbd w)).trans (le_of_eq ?_)
  refine (integral_add (h2.comp_sub_left w) h1).trans ?_
  rw [integral_sub_left_eq_self (fun z => (Metric.closedBall (0 : E3) 1).indicator (fun z => ‖z‖ ^ (-b)) z) volume w]

include ha ha' hb hb' hab in
/-- **反演公式**，对每个字 `α`。 -/
theorem HH_inv {u : Sm} (hu : Cs u) (hk : Dec a (Kc a u)) (α : List (Fin 3)) (y : E3) :
    ∫ z, eu (y - z) ^ (-b) * (pw α (lap (HH ha hk)) : E3 → ℝ) z =
      -(cF a b * cN * ∫ τ in Ioi (1 : ℝ), τ ^ (-(b + 1 + α.length)) * (pw α u : E3 → ℝ) (τ⁻¹ • y)) := by
  have ha0 : 0 ≤ a := by linarith
  set F : Sm := pw α (lap (Kc a u)) with hF
  have hF' : F = Kc a (lap (pw α u)) := by rw [hF, ← lap_pw, pw_Kc hu ha0 ha', lap_Kc (pw_cpt hu α) ha0 ha']
  obtain ⟨C, hC, hFb⟩ := hk.lap α
  obtain ⟨M, hM0, hM⟩ := conv_bd (by linarith : 0 ≤ b) hb' (s := a + 2 + α.length) (by have : (0 : ℝ) ≤ α.length := Nat.cast_nonneg _; linarith)
  set n := α.length with hn
  have hH1 : Hd ha hk 1 = HH ha hk := by ext x; simp [Hd]
  have eq1 : ∀ x : E3, (pw α (lap (HH ha hk)) : E3 → ℝ) x = ∫ τ in Ioi (1 : ℝ), gi (4 + n) F x τ := fun x => by
    rw [← Hd_lap ha hk α one_pos, hH1]
  -- 每个 `τ`
  have eqτ : ∀ τ : ℝ, 0 < τ → ∀ G : E3 → ℝ, ∫ z, eu (y - z) ^ (-b) * (τ⁻¹ ^ (4 + n) * G (τ⁻¹ • z)) = τ ^ (-(b + 1 + n)) * ∫ z, eu (τ⁻¹ • y - z) ^ (-b) * G z := fun τ hτ G => by
    have h1 := Measure.integral_comp_smul (volume : Measure E3) (fun z => eu (τ⁻¹ • y - z) ^ (-b) * G z) τ⁻¹
    rw [fr3, inv_pow, inv_inv, abs_of_pos (by positivity), smul_eq_mul] at h1
    have h2 : ∫ z, eu (τ⁻¹ • y - z) ^ (-b) * G z = τ⁻¹ ^ 3 * ∫ z, eu (τ⁻¹ • y - τ⁻¹ • z) ^ (-b) * G (τ⁻¹ • z) := by
      rw [h1, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hτ.ne', one_pow, one_mul]
    rw [h2, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show _ = τ ^ (-(b + 1 + (n : ℝ))) * (τ⁻¹ ^ 3 * (eu (τ⁻¹ • y - τ⁻¹ • z) ^ (-b) * G (τ⁻¹ • z)))
    rw [← smul_sub, eu_smul (by positivity), Real.mul_rpow (by positivity) (eu_nonneg _), Real.inv_rpow hτ.le, Real.rpow_neg hτ.le b, inv_inv]
    have e : τ⁻¹ ^ (4 + n) = τ ^ (-(b + 1 + (n : ℝ))) * (τ⁻¹ ^ 3 * τ ^ b) := by
      have e1 : τ⁻¹ ^ (4 + n) = τ ^ (-((4 : ℝ) + n)) := by rw [Real.rpow_neg hτ.le, inv_pow, ← Real.rpow_natCast]; push_cast; rfl
      have e2 : τ⁻¹ ^ 3 = τ ^ (-3 : ℝ) := by rw [Real.rpow_neg hτ.le, inv_pow, ← Real.rpow_natCast]; norm_num
      rw [e1, e2, ← Real.rpow_add hτ, ← Real.rpow_add hτ]; congr 1; ring
    rw [e]; ring
  have inn : ∀ τ : ℝ, 0 < τ → Integrable (fun z => eu (y - z) ^ (-b) * gi (4 + n) F z τ) volume := fun τ hτ => by
    have h1 := ((hM (τ⁻¹ • y)).1.const_mul C).mono' (f := fun z => eu (τ⁻¹ • y - z) ^ (-b) * (F : E3 → ℝ) z)
      (((eu_meas _).comp (measurable_const.sub measurable_id)).mul (sm_cont F).measurable).aestronglyMeasurable (ae_of_all _ fun z => by
        rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (eu_nonneg _) _), Real.norm_eq_abs]
        calc _ ≤ eu (τ⁻¹ • y - z) ^ (-b) * (C * (1 + ‖z‖) ^ (-(a + 2 + n))) := mul_le_mul_of_nonneg_left (hFb z) (Real.rpow_nonneg (eu_nonneg _) _)
          _ = _ := by ring)
    have h2 := (h1.comp_smul (R := τ⁻¹) (inv_ne_zero hτ.ne')).const_mul (τ⁻¹ ^ (4 + n) * τ⁻¹ ^ b)
    refine h2.congr (ae_of_all _ fun z => ?_)
    show τ⁻¹ ^ (4 + n) * τ⁻¹ ^ b * (eu (τ⁻¹ • y - τ⁻¹ • z) ^ (-b) * (F : E3 → ℝ) (τ⁻¹ • z)) = eu (y - z) ^ (-b) * (τ⁻¹ ^ (4 + n) * (F : E3 → ℝ) (τ⁻¹ • z))
    rw [← smul_sub, eu_smul (by positivity), Real.mul_rpow (by positivity) (eu_nonneg _)]
    have : τ⁻¹ ^ b * τ⁻¹ ^ (-b) = 1 := by rw [← Real.rpow_add (by positivity)]; simp
    calc _ = (τ⁻¹ ^ b * τ⁻¹ ^ (-b)) * (τ⁻¹ ^ (4 + n) * eu (y - z) ^ (-b) * (F : E3 → ℝ) (τ⁻¹ • z)) := by ring
      _ = _ := by rw [this]; ring
  set f : E3 × ℝ → ℝ := fun q => eu (y - q.1) ^ (-b) * gi (4 + n) F q.1 q.2 with hf
  have hfm : AEStronglyMeasurable f (volume.prod (volume.restrict (Ioi (1 : ℝ)))) :=
    (((eu_meas _).comp (measurable_const.sub measurable_fst)).mul (gi_meas _ _)).aestronglyMeasurable
  have hfi : Integrable f (volume.prod (volume.restrict (Ioi (1 : ℝ)))) := by
    rw [integrable_prod_iff' hfm]
    refine ⟨(ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun τ (hτ : 1 < τ) => inn τ (by linarith)), ?_⟩
    have h1 : IntegrableOn (fun τ : ℝ => C * M * τ ^ (-(b + 1 + (n : ℝ)))) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg _; linarith) one_pos).const_mul _
    refine h1.mono' (hfm.norm.prod_swap.integral_prod_right') ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun τ (hτ : 1 < τ) => ?_))
    have hτ0 : 0 < τ := by linarith
    rw [Real.norm_of_nonneg (integral_nonneg fun z => norm_nonneg _)]
    have e : ∀ z, ‖f (z, τ)‖ = eu (y - z) ^ (-b) * (τ⁻¹ ^ (4 + n) * |(F : E3 → ℝ) (τ⁻¹ • z)|) := fun z => by
      show ‖eu (y - z) ^ (-b) * (τ⁻¹ ^ (4 + n) * (F : E3 → ℝ) (τ⁻¹ • z))‖ = _
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (eu_nonneg _) _), Real.norm_of_nonneg (by positivity : 0 ≤ τ⁻¹ ^ (4 + n)), Real.norm_eq_abs]
    simp only [e]
    rw [eqτ τ hτ0 fun z => |(F : E3 → ℝ) z|]
    have h2 : ∫ z, eu (τ⁻¹ • y - z) ^ (-b) * |(F : E3 → ℝ) z| ≤ C * M := by
      refine (integral_mono_of_nonneg (ae_of_all _ fun z => mul_nonneg (Real.rpow_nonneg (eu_nonneg _) _) (abs_nonneg _)) ((hM (τ⁻¹ • y)).1.const_mul C) (ae_of_all _ fun z => ?_)).trans ?_
      · show eu (τ⁻¹ • y - z) ^ (-b) * |(F : E3 → ℝ) z| ≤ C * (eu (τ⁻¹ • y - z) ^ (-b) * (1 + ‖z‖) ^ (-(a + 2 + n)))
        calc _ ≤ eu (τ⁻¹ • y - z) ^ (-b) * (C * (1 + ‖z‖) ^ (-(a + 2 + n))) := mul_le_mul_of_nonneg_left (hFb z) (Real.rpow_nonneg (eu_nonneg _) _)
          _ = _ := by ring
      · rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hM _).2 hC
    calc _ ≤ τ ^ (-(b + 1 + (n : ℝ))) * (C * M) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have e1 : ∀ z, eu (y - z) ^ (-b) * (pw α (lap (HH ha hk)) : E3 → ℝ) z = ∫ τ in Ioi (1 : ℝ), f (z, τ) := fun z => by
    rw [eq1, ← integral_const_mul]
  simp only [e1]
  rw [integral_integral_swap (f := fun z τ => f (z, τ)) hfi, ← integral_const_mul, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 1 < τ) => ?_
  have hτ0 : 0 < τ := by linarith
  show ∫ z, eu (y - z) ^ (-b) * (τ⁻¹ ^ (4 + n) * (F : E3 → ℝ) (τ⁻¹ • z)) = _
  rw [eqτ τ hτ0 (F : E3 → ℝ), hF', (riesz_inv ha ha' hb hb' hab (pw_cpt hu α) _).2]
  ring

end inv

/-- `𝒰(x) = ∫_0^∞ τ^{-b-1} u(x/τ) dτ`。 -/
noncomputable def UU (b : ℝ) (u : Sm) (x : E3) : ℝ := ∫ τ in Ioi (0 : ℝ), τ ^ (-(b + 1)) * (u : E3 → ℝ) (τ⁻¹ • x)

lemma UU_eq {b : ℝ} {u : Sm} (hr : Rad (u : E3 → ℝ)) {x : E3} (hx : x ≠ 0) : UU b u x = eu x ^ (-b) * UU b u e1 := by
  refine hom_rad (fun x x' h => ?_) (fun t x ht => ?_) eu_e1 hx
  · refine setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) => ?_
    show τ ^ (-(b + 1)) * (u : E3 → ℝ) (τ⁻¹ • x) = τ ^ (-(b + 1)) * (u : E3 → ℝ) (τ⁻¹ • x')
    rw [hr (τ⁻¹ • x) (τ⁻¹ • x') (by rw [eu_smul (by positivity), eu_smul (by positivity), h])]
  · have h1 := integral_comp_mul_left_Ioi (fun τ : ℝ => τ ^ (-(b + 1)) * (u : E3 → ℝ) (τ⁻¹ • t • x)) 0 ht
    rw [mul_zero, smul_eq_mul] at h1
    have h2 : UU b u (t • x) = t * ∫ σ in Ioi (0 : ℝ), (t * σ) ^ (-(b + 1)) * (u : E3 → ℝ) ((t * σ)⁻¹ • t • x) := by
      rw [h1, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]; rfl
    rw [h2, UU, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun σ (hσ : 0 < σ) => ?_
    show t * ((t * σ) ^ (-(b + 1)) * (u : E3 → ℝ) ((t * σ)⁻¹ • t • x)) = t ^ (-b) * (σ ^ (-(b + 1)) * (u : E3 → ℝ) (σ⁻¹ • x))
    rw [smul_smul, mul_inv, mul_comm t⁻¹ σ⁻¹, mul_assoc σ⁻¹, inv_mul_cancel₀ ht.ne', mul_one, Real.mul_rpow ht.le hσ.le]
    have : t * t ^ (-(b + 1)) = t ^ (-b) := by
      nth_rewrite 1 [← Real.rpow_one t]
      rw [← Real.rpow_add ht]; congr 1; ring
    rw [← this]; ring

/-- 被积函数的可积性。 -/
lemma UU_int {b : ℝ} (hb : 0 < b) {u : Sm} (hu : Cs u) {x : E3} (hx : x ≠ 0) : IntegrableOn (fun τ : ℝ => τ ^ (-(b + 1)) * (u : E3 → ℝ) (τ⁻¹ • x)) (Ioi 0) := by
  obtain ⟨ρ, hρ⟩ := hu.isCompact.isBounded.subset_closedBall (0 : E3)
  obtain ⟨M, hM⟩ := (sm_cont u).bounded_above_of_compact_support hu
  have hx0 := norm_pos_iff.2 hx
  set δ := ‖x‖ / (|ρ| + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have h1 : IntegrableOn (fun τ : ℝ => M * τ ^ (-(b + 1))) (Ioi (δ / 2)) := (integrableOn_Ioi_rpow_of_lt (by linarith) (by positivity)).const_mul M
  have h2 : IntegrableOn ((Ioi (δ / 2)).indicator fun τ : ℝ => M * τ ^ (-(b + 1))) (Ioi 0) := ((integrable_indicator_iff measurableSet_Ioi).2 h1).integrableOn
  refine h2.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun τ (hτ : 0 < τ) => ?_))
  · exact ((measurable_id.pow_const _).mul ((sm_cont u).measurable.comp (measurable_inv.smul_const x))).aestronglyMeasurable
  · by_cases h : δ / 2 < τ
    · rw [indicator_of_mem (show τ ∈ Ioi (δ / 2) from h), norm_mul, Real.norm_of_nonneg (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_right (hM _) (by positivity)
    · rw [indicator_of_notMem (show τ ∉ Ioi (δ / 2) from h)]
      have : (u : E3 → ℝ) (τ⁻¹ • x) = 0 := by
        by_contra hne
        have h2 := hρ (subset_tsupport _ hne)
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hτ.le, inv_mul_le_iff₀ hτ] at h2
        have h3 : ‖x‖ ≤ τ * (|ρ| + 1) := h2.trans (mul_le_mul_of_nonneg_left (by linarith [le_abs_self ρ]) hτ.le)
        rw [← div_le_iff₀ (by positivity)] at h3
        linarith
      rw [this, mul_zero, norm_zero]

/-- `c_u > 0`。 -/
lemma UU_pos {b : ℝ} (hb : 0 < b) {u : Sm} (hu : Cs u) (h0 : ∀ x : E3, 0 ≤ (u : E3 → ℝ) x) (h1 : 0 < (u : E3 → ℝ) 0) : 0 < UU b u e1 := by
  have hI := UU_int hb hu e1_ne
  have hn : ∀ᵐ τ ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ τ ^ (-(b + 1)) * (u : E3 → ℝ) (τ⁻¹ • e1) :=
    (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun τ (hτ : 0 < τ) => mul_nonneg (by positivity) (h0 _))
  rw [UU, integral_pos_iff_support_of_nonneg_ae hn hI]
  have h2 : Tendsto (fun τ : ℝ => (u : E3 → ℝ) (τ⁻¹ • e1)) atTop (𝓝 ((u : E3 → ℝ) 0)) := by
    have h3 : Tendsto (fun τ : ℝ => τ⁻¹ • (e1 : E3)) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const (e1 : E3)
      rwa [zero_smul] at this
    exact ((sm_cont u).tendsto 0).comp h3
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h2.eventually (lt_mem_nhds h1))
  have h4 : Ioi (max N 0) ⊆ (Function.support fun τ : ℝ => τ ^ (-(b + 1)) * (u : E3 → ℝ) (τ⁻¹ • e1)) ∩ Ioi 0 := fun τ hτ => by
    have h5 : N ≤ τ := (le_max_left _ _).trans (le_of_lt hτ)
    have h6 : 0 < τ := lt_of_le_of_lt (le_max_right _ _) hτ
    exact ⟨(mul_pos (Real.rpow_pos_of_pos h6 _) (hN τ h5)).ne', h6⟩
  rw [Measure.restrict_apply' measurableSet_Ioi]
  exact lt_of_lt_of_le (by simp) (measure_mono h4)

end FC

end Flow

end ConformalPhi4
