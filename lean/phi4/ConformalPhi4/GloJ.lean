/-
引理 15.12：`t^{Δ+|α|} ∂^α B(x₀) = X(w₁) + ∫ g φ + X(w₂)`。
-/
import ConformalPhi4.GloI

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

namespace CD

variable (D : CD) (hrad : Rad (D.g : E3 → ℝ)) (hΔ : 4 * D.Δ ≤ 3) (hΔ1 : 7 / 10 ≤ D.Δ)

/-- `∂^α B(x₀)` 的向量。 -/
noncomputable def kvT (T : ℝ) (α : List (Fin 3)) (x₀ : E3) : HW := (D.kT_mem T α x₀).toLp

/-- 对固定的噪声点，核有界，所以乘可积函数可积。 -/
lemma kS_i (p : ℝ × E3) {g : E3 → ℝ} (hg : Integrable g volume) : Integrable (fun y => g y * D.kS [] y p) volume := by
  have hm : Measurable fun y => D.kS [] y p := (D.kS_joint []).comp (measurable_id.prodMk measurable_const)
  refine hg.mul_bdd (c := |D.cS [] * p.1 ^ (1 - D.Δ)|) hm.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, kS]
  split_ifs with h
  · exact (D.S_small [] h _).trans (le_abs_self _)
  · rw [abs_zero]; exact abs_nonneg _

include hrad hΔ hΔ1 in
/-- **分解。** 常数只依赖 `D, L, N, n`。 -/
theorem vec_dec {L : ℝ} (hL : 1 ≤ L) (N n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ α : List (Fin 3), α.length ≤ n → ∀ t : ℝ, 1 ≤ t → ∀ (x₀ : E3) (d : ℝ), C * t ≤ d →
    ∃ (g : Sm) (hg : Cs g) (w₁ w₂ : HW), D.lm t α • D.kvT (L * t) α x₀ = w₁ + (D.Fs hg + w₂) ∧ (∀ y : E3, d < ‖y - x₀‖ → (g : E3 → ℝ) y = 0) ∧
    (∀ l : List (Fin 3), l.length ≤ N → ∀ y : E3, |(pw l g : E3 → ℝ) y| ≤ C * t ^ (D.Δ - 3) * t⁻¹ ^ l.length * vp t x₀ y) ∧
    ‖w₁‖ ^ 2 ≤ C ∧ ‖D.Fs hg‖ ^ 2 ≤ C ∧ ‖w₂‖ ^ 2 ≤ C * (t / d) ^ (438 / 100 : ℝ) ∧ ∀ x : E3, ⟪w₁, D.kv [] x⟫ = 0 := by
  obtain ⟨C₁, hC₁, H⟩ := D.ex_near hrad hΔ hL N n
  have h3' : 0 < 3 - 2 * D.Δ := by linarith [D.hΔ']
  have hcV : 0 ≤ D.cV := by unfold cV; positivity
  have hI4 := I4_nonneg; have hI3 := I3_nonneg
  have hL0 : 0 < L := by linarith
  set A₂ := D.cV * C₁ ^ 2 * (I4 + I4 ^ 2) with hA₂
  set A₃ := D.cV * C₁ ^ 2 * (64 * L ^ 9 * (I3 + I3 ^ 2)) with hA₃
  set A₀ := (∑ l ∈ wds n, D.cS l) ^ 2 with hA₀
  have p2 : 0 ≤ A₂ := by positivity
  have p3 : 0 ≤ A₃ := by positivity
  have p0 : 0 ≤ A₀ := by positivity
  refine ⟨C₁ + A₂ + A₃ + 3 * (A₀ + A₂ + A₃), by linarith, fun α hα t ht x₀ d hd => ?_⟩
  have ht0 : 0 < t := by linarith
  have hC₁t : C₁ * t ≤ d := (mul_le_mul_of_nonneg_right (by linarith) ht0.le).trans hd
  have htd : t ≤ d := (le_mul_of_one_le_left ht0.le hC₁).trans hC₁t
  have hd0 : 0 < d := by linarith
  obtain ⟨g, h, hg, e1, g1, g2, h1, h2⟩ := H α hα t ht0 x₀ d hC₁t
  obtain ⟨hi, h3⟩ := D.far_vec (by linarith) hL ht htd hΔ hΔ1 h1 h2
  have hgi := sm_i hg
  have hs : (t / d) ^ (438 / 100 : ℝ) ≤ 1 := Real.rpow_le_one (by positivity) ((div_le_one hd0).2 htd) (by norm_num)
  have hs0 : 0 ≤ (t / d) ^ (438 / 100 : ℝ) := by positivity
  set w₂ : HW := D.Fw (sm_m h) hi with hw₂
  have n2 : ‖w₂‖ ^ 2 ≤ A₃ * (t / d) ^ (438 / 100 : ℝ) := nrm_le _ (by positivity) h3
  have n3 : ‖D.Fs hg‖ ^ 2 ≤ A₂ := D.near_vec (by linarith) ht hg fun y => by simpa using g2 [] (Nat.zero_le _) y
  have n0 : ‖D.lm t α • D.kvT (L * t) α x₀‖ ^ 2 ≤ A₀ := by
    have hT : 1 ≤ L * t := by nlinarith
    have hlam := D.lm_pos ht0 α
    rw [norm_smul, mul_pow, Real.norm_of_nonneg hlam.le]
    have k1 : ‖D.kvT (L * t) α x₀‖ ^ 2 ≤ D.cS α ^ 2 * (L * t) ^ (-(2 * (D.Δ + α.length))) := nrm_le _ (by positivity) (D.kT_sq α x₀ hT)
    have k2 : D.cS α ≤ ∑ l ∈ wds n, D.cS l := Finset.single_le_sum (fun l _ => D.cS_nonneg l) (mem_wds.2 hα)
    have k3 : D.lm t α ^ 2 * (L * t) ^ (-(2 * (D.Δ + α.length))) ≤ 1 := by
      have hα0 : (0 : ℝ) ≤ α.length := Nat.cast_nonneg _
      have k4 : (L * t) ^ (-(2 * (D.Δ + α.length))) ≤ t ^ (-(2 * (D.Δ + α.length))) := Real.rpow_le_rpow_of_nonpos ht0 (le_mul_of_one_le_left ht0.le hL) (by linarith [D.hΔ])
      refine (mul_le_mul_of_nonneg_left k4 (sq_nonneg _)).trans (le_of_eq ?_)
      rw [lm, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0, ← Real.rpow_zero t]; congr 1; push_cast; ring
    have k5 := D.cS_nonneg α
    calc _ ≤ D.lm t α ^ 2 * (D.cS α ^ 2 * (L * t) ^ (-(2 * (D.Δ + α.length)))) := mul_le_mul_of_nonneg_left k1 (sq_nonneg _)
      _ = D.cS α ^ 2 * (D.lm t α ^ 2 * (L * t) ^ (-(2 * (D.Δ + α.length)))) := by ring
      _ ≤ D.cS α ^ 2 * 1 := mul_le_mul_of_nonneg_left k3 (sq_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact pow_le_pow_left₀ k5 k2 2
  refine ⟨g, hg, D.lm t α • D.kvT (L * t) α x₀ - (D.Fs hg + w₂), w₂, by abel, g1, fun l hl y => ?_, ?_, ?_, ?_, fun x => ?_⟩
  · refine (g2 l hl y).trans ?_
    have := vp_pos ht0 x₀ y
    have hc : C₁ ≤ C₁ + A₂ + A₃ + 3 * (A₀ + A₂ + A₃) := by linarith
    gcongr
  · set a := D.lm t α • D.kvT (L * t) α x₀; set b := D.Fs hg
    have k1 : ‖a - (b + w₂)‖ ≤ ‖a‖ + (‖b‖ + ‖w₂‖) := (norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    have k2 : ‖a - (b + w₂)‖ ^ 2 ≤ (‖a‖ + (‖b‖ + ‖w₂‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) k1 2
    have k3 : ‖w₂‖ ^ 2 ≤ A₃ := n2.trans (mul_le_of_le_one_right p3 hs)
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖w₂‖), sq_nonneg (‖b‖ - ‖w₂‖)]
  · linarith
  · exact n2.trans (mul_le_mul_of_nonneg_right (by linarith) hs0)
  · -- 正交
    have hfe : (fun z => (pw α (D.NT (L * t)) : E3 → ℝ) (x₀ - z)) = (D.fT α (L * t) x₀ : E3 → ℝ) := funext fun z => (D.fT_apply α (L * t) x₀ z).symm
    have hlam := D.lm_pos ht0 α
    have hfi : Integrable (D.fT α (L * t) x₀ : E3 → ℝ) volume := by
      have e2 : (D.fT α (L * t) x₀ : E3 → ℝ) = fun y => (D.lm t α)⁻¹ * ((g : E3 → ℝ) y + (h : E3 → ℝ) y) := funext fun y => by rw [← e1 y]; field_simp
      rw [e2]; exact (hgi.add hi).const_mul _
    have hF : ∀ p, D.lm t α * D.Fv (D.fT α (L * t) x₀ : E3 → ℝ) p = D.Fv (g : E3 → ℝ) p + D.Fv (h : E3 → ℝ) p := fun p => by
      unfold Fv
      rw [← integral_const_mul, ← integral_add (D.kS_i p hgi) (D.kS_i p hi)]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      show D.lm t α * ((D.fT α (L * t) x₀ : E3 → ℝ) y * D.kS [] y p) = (g : E3 → ℝ) y * D.kS [] y p + (h : E3 → ℝ) y * D.kS [] y p
      rw [← mul_assoc, e1, add_mul]
    have hT : 0 < L * t := by positivity
    have h0 := D.v1_orth hrad α hT x₀ x
    rw [hfe] at h0
    have mk := D.kS_mem [] x
    have mT := D.kT_mem (L * t) α x₀
    have mf := D.Fv_mem (sm_m (D.fT α (L * t) x₀)) hfi
    have mg := D.Fv_mem (sm_m g) hgi
    have mh := D.Fv_mem (sm_m h) hi
    have j1 : Integrable (fun p => D.kS [] x p * D.kT (L * t) α x₀ p) volume := mk.integrable_mul mT
    have j2 : Integrable (fun p => D.kS [] x p * D.Fv (D.fT α (L * t) x₀ : E3 → ℝ) p) volume := mk.integrable_mul mf
    have j3 : Integrable (fun p => D.kS [] x p * D.Fv (g : E3 → ℝ) p) volume := mk.integrable_mul mg
    have j4 : Integrable (fun p => D.kS [] x p * D.Fv (h : E3 → ℝ) p) volume := mk.integrable_mul mh
    simp only [mul_sub] at h0
    rw [integral_sub j1 j2] at h0
    have k1 : ⟪D.kv [] x, D.kvT (L * t) α x₀⟫ = ∫ p, D.kS [] x p * D.kT (L * t) α x₀ p := inner_toLp mk mT
    have k2 : ⟪D.kv [] x, D.Fs hg⟫ = ∫ p, D.kS [] x p * D.Fv (g : E3 → ℝ) p := inner_toLp mk mg
    have k3 : ⟪D.kv [] x, w₂⟫ = ∫ p, D.kS [] x p * D.Fv (h : E3 → ℝ) p := inner_toLp mk mh
    have k4 : D.lm t α * ∫ p, D.kS [] x p * D.Fv (D.fT α (L * t) x₀ : E3 → ℝ) p = (∫ p, D.kS [] x p * D.Fv (g : E3 → ℝ) p) + ∫ p, D.kS [] x p * D.Fv (h : E3 → ℝ) p := by
      rw [← integral_const_mul, ← integral_add j3 j4]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      show D.lm t α * (D.kS [] x p * D.Fv (D.fT α (L * t) x₀ : E3 → ℝ) p) = D.kS [] x p * D.Fv (g : E3 → ℝ) p + D.kS [] x p * D.Fv (h : E3 → ℝ) p
      rw [← mul_add, ← hF p]; ring
    rw [real_inner_comm, inner_sub_right, inner_add_right, inner_smul_right, k1, k2, k3, ← k4, sub_eq_zero.1 h0, sub_self]

end CD

end FC

end Flow

end ConformalPhi4
