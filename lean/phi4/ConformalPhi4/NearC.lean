/-
引理 15.12，近处：已揭示的部分，与未揭示的部分合起来。
-/
import ConformalPhi4.NearB

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

open Classical in
section

variable {s : SD} {b : Sm} {S : Strat (s.alg b).C} {σ : (s.alg b).C → Yc} {g : Sm} {x₀ : E3} {d Cg : ℝ}

/-- `x₀` 附近的块。 -/
def nr (s : SD) (x₀ : E3) (d : ℝ) (Q : Blk) : Prop := ‖(ct s.L Q : E3) - x₀‖ ≤ d + 2 * tJ s

lemma TF.abs_bd (T : TF s g x₀ d Cg) (y : E3) : |(g : E3 → ℝ) y| ≤ Cg * tJ s ^ (s.D.Δ - 3) * vp (tJ s) x₀ y := by
  simpa using T.bd [] (Nat.zero_le _) y

lemma TF.l1 (T : TF s g x₀ d Cg) : ∫ y, |(g : E3 → ℝ) y| ≤ Cg * tJ s ^ s.D.Δ * (1 + I4) := by
  have ht := tJ_pos (s := s); have hC := T.C0
  refine (integral_mono (sm_i T.cs).abs ((vp_int ht x₀).const_mul _) T.abs_bd).trans ?_
  rw [integral_const_mul, vp_val ht]
  have e : tJ s ^ (s.D.Δ - 3) * tJ s ^ 3 = tJ s ^ s.D.Δ := by
    rw [← Real.rpow_natCast (tJ s) 3, ← Real.rpow_add ht]; congr 1; push_cast; ring
  calc _ = Cg * (tJ s ^ (s.D.Δ - 3) * tJ s ^ 3) * I4 := by ring
    _ ≤ _ := by rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **已揭示的部分。** -/
theorem rev_sq (T : TF s g x₀ d Cg) (hreg : ∀ y : E3, ‖y - x₀‖ ≤ d → ∀ k, |y k| ≤ s.M) (hΔ : 4 * s.D.Δ ≤ 3) {κ : ℝ} (hκ : 0 < κ) (Φ : Sm) :
    (∫ x, (g : E3 → ℝ) x * (Φ : E3 → ℝ) x) ^ 2 ≤ Cg ^ 2 * (1 + I4) ^ 2 / κ + 40 * κ * Cg ^ 2 * (1 + I4) * ∑ Q ∈ (fin' S σ).filter (nr s x₀ d), vp (tJ s) x₀ (ct s.L Q) * en s.D.Δ s.L Φ Q := by
  have ht := tJ_pos (s := s); have hC := T.C0; have hI := I4_nonneg
  set t := tJ s with htd
  set Δ := s.D.Δ with hΔd
  set I := Cg * t ^ Δ * (1 + I4) with hId
  have hI0 : 0 < I := by positivity
  have hgi := sm_i T.cs
  have hc := sm_cont g; have hΦ := sm_cont Φ
  have i2 : Integrable (fun x => |(g : E3 → ℝ) x| * (Φ : E3 → ℝ) x ^ 2) volume := (hc.abs.mul (hΦ.pow 2)).integrable_of_hasCompactSupport (T.cs.comp_left (g := abs) abs_zero).mul_right
  have i4 : Integrable (fun x => |(g : E3 → ℝ) x| * (Φ : E3 → ℝ) x ^ 4) volume := (hc.abs.mul (hΦ.pow 4)).integrable_of_hasCompactSupport (T.cs.comp_left (g := abs) abs_zero).mul_right
  set X := ∫ x, (g : E3 → ℝ) x * (Φ : E3 → ℝ) x with hX
  -- Cauchy–Schwarz
  have h1 : X ^ 2 ≤ I * ∫ x, |(g : E3 → ℝ) x| * (Φ : E3 → ℝ) x ^ 2 := by
    have h2 : X ^ 2 ≤ ∫ x, (X ^ 2 / (2 * I) * |(g : E3 → ℝ) x| + I / 2 * (|(g : E3 → ℝ) x| * (Φ : E3 → ℝ) x ^ 2)) := by
      have e : X ^ 2 = ∫ x, X * ((g : E3 → ℝ) x * (Φ : E3 → ℝ) x) := by rw [integral_const_mul]; ring
      refine le_trans (le_of_eq e) ?_
      refine integral_mono ((gYi T.cs Φ).const_mul _) ((hgi.abs.const_mul _).add (i2.const_mul _)) fun x => ?_
      show X * ((g : E3 → ℝ) x * (Φ : E3 → ℝ) x) ≤ X ^ 2 / (2 * I) * |(g : E3 → ℝ) x| + I / 2 * (|(g : E3 → ℝ) x| * (Φ : E3 → ℝ) x ^ 2)
      have h3 : X * ((g : E3 → ℝ) x * (Φ : E3 → ℝ) x) ≤ |(g : E3 → ℝ) x| * (|X| * |(Φ : E3 → ℝ) x|) := by
        refine (le_abs_self _).trans (le_of_eq ?_); rw [abs_mul, abs_mul]; ring
      have h4 : |X| * |(Φ : E3 → ℝ) x| ≤ X ^ 2 / (2 * I) + I / 2 * (Φ : E3 → ℝ) x ^ 2 := by
        have h5 : 0 ≤ (|X| - I * |(Φ : E3 → ℝ) x|) ^ 2 / (2 * I) := by positivity
        have h6 : (|X| - I * |(Φ : E3 → ℝ) x|) ^ 2 / (2 * I) = X ^ 2 / (2 * I) + I / 2 * (Φ : E3 → ℝ) x ^ 2 - |X| * |(Φ : E3 → ℝ) x| := by
          rw [← sq_abs X, ← sq_abs ((Φ : E3 → ℝ) x)]; field_simp; ring
        linarith
      refine h3.trans ((mul_le_mul_of_nonneg_left h4 (abs_nonneg _)).trans (le_of_eq (by ring)))
    rw [integral_add (hgi.abs.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul] at h2
    have h7 : X ^ 2 / (2 * I) * ∫ x, |(g : E3 → ℝ) x| ≤ X ^ 2 / (2 * I) * I := mul_le_mul_of_nonneg_left T.l1 (by positivity)
    have h8 : X ^ 2 / (2 * I) * I = X ^ 2 / 2 := by field_simp
    linarith
  -- Young
  have hP : 0 < t ^ Δ := by positivity
  have h2 : ∫ x, |(g : E3 → ℝ) x| * (Φ : E3 → ℝ) x ^ 2 ≤ ((t ^ Δ) ^ 2)⁻¹ * κ⁻¹ * I + κ * (t ^ Δ) ^ 2 * ∫ x, |(g : E3 → ℝ) x| * (Φ : E3 → ℝ) x ^ 4 := by
    have h3 : ∫ x, |(g : E3 → ℝ) x| * (Φ : E3 → ℝ) x ^ 2 ≤ ∫ x, (((t ^ Δ) ^ 2)⁻¹ * κ⁻¹ * |(g : E3 → ℝ) x| + κ * (t ^ Δ) ^ 2 * (|(g : E3 → ℝ) x| * (Φ : E3 → ℝ) x ^ 4)) := by
      refine integral_mono i2 ((hgi.abs.const_mul _).add (i4.const_mul _)) fun x => ?_
      show |(g : E3 → ℝ) x| * (Φ : E3 → ℝ) x ^ 2 ≤ ((t ^ Δ) ^ 2)⁻¹ * κ⁻¹ * |(g : E3 → ℝ) x| + κ * (t ^ Δ) ^ 2 * (|(g : E3 → ℝ) x| * (Φ : E3 → ℝ) x ^ 4)
      set r := (Φ : E3 → ℝ) x ^ 2 with hr
      have h4 : r ≤ ((t ^ Δ) ^ 2)⁻¹ * κ⁻¹ + κ * (t ^ Δ) ^ 2 * r ^ 2 := by
        set q := κ * (t ^ Δ) ^ 2 with hq
        have hq0 : 0 < q := by positivity
        have e : ((t ^ Δ) ^ 2)⁻¹ * κ⁻¹ = q⁻¹ := by rw [hq, mul_inv, mul_comm]
        have h5 : 0 ≤ (1 - q * r) ^ 2 / q := by positivity
        have h6 : (1 - q * r) ^ 2 / q = q⁻¹ - 2 * r + q * r ^ 2 := by field_simp; ring
        have h7 : 0 ≤ r := sq_nonneg _
        rw [e]; linarith
      have e4 : (Φ : E3 → ℝ) x ^ 4 = r ^ 2 := by rw [hr]; ring
      rw [e4]
      calc _ ≤ |(g : E3 → ℝ) x| * (((t ^ Δ) ^ 2)⁻¹ * κ⁻¹ + κ * (t ^ Δ) ^ 2 * r ^ 2) := mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
        _ = _ := by ring
    rw [integral_add (hgi.abs.const_mul _) (i4.const_mul _), integral_const_mul, integral_const_mul] at h3
    refine h3.trans (add_le_add (mul_le_mul_of_nonneg_left T.l1 (by positivity)) le_rfl)
  -- 四次的部分
  have h3 : ∫ x, |(g : E3 → ℝ) x| * (Φ : E3 → ℝ) x ^ 4 ≤ ∑ Q ∈ (fin' S σ).filter (nr s x₀ d), 40 * Cg * t ^ (Δ - 3) * t ^ (3 - 4 * Δ) * (vp t x₀ (ct s.L Q) * en Δ s.L Φ Q) := by
    have e1 : ∫ x, |(g : E3 → ℝ) x| * (Φ : E3 → ℝ) x ^ 4 = ∫ x in ⋃ Q ∈ fin' S σ, Qh s.L Q, |(g : E3 → ℝ) x| * (Φ : E3 → ℝ) x ^ 4 := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
      have h4 : (g : E3 → ℝ) x = 0 := by
        by_contra h5
        have h6 : ‖x - x₀‖ ≤ d := by by_contra h7; exact h5 (T.supp x (not_le.1 h7))
        obtain ⟨Q, hQ, h8⟩ := fin_cover (S := S) (σ := σ) (hreg x h6)
        exact hx (mem_iUnion₂.2 ⟨Q, hQ, h8⟩)
      rw [h4, abs_zero, zero_mul]
    rw [e1, integral_biUnion_finset _ (fun Q _ => Qh_meas Q) (fun Q hQ Q' hQ' hne => Set.disjoint_left.2 fun x h h' => hne (fin_disj hQ hQ' h h')) fun Q _ => i4.integrableOn, Finset.sum_filter]
    refine Finset.sum_le_sum fun Q hQ => ?_
    have hl := (mem_fin'.1 hQ).1
    have hq : (0 : ℝ) < (s.L : ℝ) ^ Q.lev := by have := s.L0; positivity
    have hle := lev_tJ hl
    have k1 : ∫ x in Qh s.L Q, |(g : E3 → ℝ) x| * (Φ : E3 → ℝ) x ^ 4 ≤ GT s x₀ d Cg Q * ∫ x in Qh s.L Q, (Φ : E3 → ℝ) x ^ 4 := by
      have i5 : IntegrableOn (fun x => (Φ : E3 → ℝ) x ^ 4) (Qh s.L Q) volume := ((hΦ.pow 4).continuousOn.integrableOn_compact (Cq_cpt s.L Q)).mono_set (Qh_Cq Q)
      rw [← integral_const_mul]
      refine setIntegral_mono_on i4.integrableOn (i5.const_mul _) (Qh_meas Q) fun x hx => ?_
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      simpa using T.GQ hl (Qh_Cq Q hx) (l := []) (Nat.zero_le _) (y := x) (by rw [sub_self, norm_zero]; exact hq.le)
    have k2 : ∫ x in Qh s.L Q, (Φ : E3 → ℝ) x ^ 4 ≤ t ^ (3 - 4 * Δ) * en Δ s.L Φ Q := by
      have h9 : 0 ≤ ∫ x in Qh s.L Q, (Φ : E3 → ℝ) x ^ 4 := integral_nonneg fun _ => by positivity
      have e2 : ∫ x in Qh s.L Q, (Φ : E3 → ℝ) x ^ 4 = ((s.L : ℝ) ^ Q.lev) ^ (3 - 4 * Δ) * en Δ s.L Φ Q := by
        rw [en, ← mul_assoc, ← Real.rpow_add hq, show 3 - 4 * Δ + (4 * Δ - 3) = 0 by ring, Real.rpow_zero, one_mul]
      rw [e2]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hq.le hle (by linarith)) (en_nonneg _ _)
    refine k1.trans ((mul_le_mul_of_nonneg_left k2 (GT_nonneg hC.le Q)).trans ?_)
    unfold GT nr
    split_ifs
    · exact le_of_eq (by ring)
    · rw [zero_mul]
  have h4 := mul_le_mul_of_nonneg_left h2 hI0.le
  have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ I * (κ * (t ^ Δ) ^ 2))
  rw [← Finset.mul_sum] at h5
  set Se := ∑ Q ∈ (fin' S σ).filter (nr s x₀ d), vp t x₀ (ct s.L Q) * en Δ s.L Φ Q
  have e5 : (t ^ Δ) ^ 2 * (t ^ Δ * (t ^ (Δ - 3) * t ^ (3 - 4 * Δ))) = 1 := by
    rw [← Real.rpow_natCast (t ^ Δ) 2, ← Real.rpow_mul ht.le, ← Real.rpow_add ht, ← Real.rpow_add ht, ← Real.rpow_add ht, ← Real.rpow_zero t]; congr 1; push_cast; ring
  calc X ^ 2 ≤ I * (((t ^ Δ) ^ 2)⁻¹ * κ⁻¹ * I + κ * (t ^ Δ) ^ 2 * ∫ x, |(g : E3 → ℝ) x| * (Φ : E3 → ℝ) x ^ 4) := h1.trans h4
    _ = I * I * ((t ^ Δ) ^ 2)⁻¹ / κ + I * (κ * (t ^ Δ) ^ 2) * ∫ x, |(g : E3 → ℝ) x| * (Φ : E3 → ℝ) x ^ 4 := by ring
    _ ≤ I * I * ((t ^ Δ) ^ 2)⁻¹ / κ + I * (κ * (t ^ Δ) ^ 2) * (40 * Cg * t ^ (Δ - 3) * t ^ (3 - 4 * Δ) * Se) := add_le_add le_rfl h5
    _ = Cg ^ 2 * (1 + I4) ^ 2 * ((t ^ Δ) ^ 2 * ((t ^ Δ) ^ 2)⁻¹) / κ + 40 * κ * Cg ^ 2 * (1 + I4) * Se * ((t ^ Δ) ^ 2 * (t ^ Δ * (t ^ (Δ - 3) * t ^ (3 - 4 * Δ)))) := by rw [hId]; ring
    _ = _ := by rw [e5, mul_inv_cancel₀ (by positivity), mul_one, mul_one]

/-- **响应的总量的平方。** -/
theorem Ut_sq (hΔ : 4 * s.D.Δ ≤ 3) (hC : 0 < Cg) {κ : ℝ} (hκ : 0 < κ) {v : VB s} (hS : SM v) (σ : (s.alg b).C → Yc) :
    Ut v b (GT s x₀ d Cg) σ ^ 2 ≤ (cU v * (40 * cSm s * Cg)) ^ 2 * (6 * I4) * (κ * ∑ Q ∈ (fin' (St b (K0 s)) σ).filter (nr s x₀ d), vp (tJ s) x₀ (ct s.L Q) + 6 * I4 / κ) := by
  have ht := tJ_pos (s := s); have hI := I4_nonneg
  have hcS := cSm_nonneg (s := s)
  set F := fin' (St b (K0 s)) σ with hF
  set r : Blk → ℝ := fun Q => (s.L : ℝ) ^ Q.lev / tJ s with hr
  have hr0 : ∀ Q, 0 < r Q := fun Q => by have := s.L0; positivity
  have hr1 : ∀ Q ∈ F, r Q ≤ 1 := fun Q hQ => (div_le_one ht).2 (lev_tJ (mem_fin'.1 hQ).1)
  have hv : ∀ Q, 0 < vp (tJ s) x₀ (ct s.L Q) := fun Q => vp_pos ht _ _
  set N : Blk → ℝ := fun Q => if nr s x₀ d Q then vp (tJ s) x₀ (ct s.L Q) else 0 with hN
  have hN0 : ∀ Q, 0 ≤ N Q := fun Q => by rw [hN]; dsimp only; split_ifs; exacts [(hv Q).le, le_rfl]
  have hNv : ∀ Q, N Q ≤ vp (tJ s) x₀ (ct s.L Q) := fun Q => by rw [hN]; dsimp only; split_ifs; exacts [le_rfl, (hv Q).le]
  have h1 : ∑ Q ∈ F.filter (fun Q => 1 ≤ Q.lev), aQ s (GT s x₀ d Cg) Q ≤ 40 * cSm s * Cg * ∑ Q ∈ F, N Q * r Q ^ (3 - s.D.Δ) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun Q _ _ => aQ_nonneg (GT_nonneg hC.le) Q).trans (Finset.sum_le_sum fun Q hQ => le_of_eq ?_)
    have e : tJ s ^ (s.D.Δ - 3) * ((s.L : ℝ) ^ Q.lev) ^ (3 - s.D.Δ) = r Q ^ (3 - s.D.Δ) := by
      rw [hr]; dsimp only
      rw [Real.div_rpow (by have := s.L0; positivity) ht.le, show s.D.Δ - 3 = -(3 - s.D.Δ) by ring, Real.rpow_neg ht.le]; ring
    have e2 : GT s x₀ d Cg Q = 40 * Cg * tJ s ^ (s.D.Δ - 3) * N Q := by
      have e3 : N Q = if nr s x₀ d Q then vp (tJ s) x₀ (ct s.L Q) else 0 := rfl
      rw [e3]
      by_cases h : nr s x₀ d Q
      · rw [if_pos h]; exact if_pos h
      · rw [if_neg h, mul_zero]; exact if_neg h
    unfold aQ
    rw [e2, ← e]; ring
  have h2 : (∑ Q ∈ F, N Q * r Q ^ (3 - s.D.Δ)) ^ 2 ≤ (∑ Q ∈ F, N Q * r Q ^ 3) * ∑ Q ∈ F, N Q * r Q ^ (3 - 2 * s.D.Δ) := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul _ (fun Q _ => mul_nonneg (hN0 Q) (pow_nonneg (hr0 Q).le _)) (fun Q _ => mul_nonneg (hN0 Q) (Real.rpow_nonneg (hr0 Q).le _)) fun Q _ => ?_
    have e : (r Q ^ (3 - s.D.Δ)) ^ 2 = r Q ^ 3 * r Q ^ (3 - 2 * s.D.Δ) := by
      rw [← Real.rpow_natCast (r Q ^ (3 - s.D.Δ)) 2, ← Real.rpow_mul (hr0 Q).le, ← Real.rpow_natCast (r Q) 3, ← Real.rpow_add (hr0 Q)]; congr 1; push_cast; ring
    rw [mul_pow, e]; ring
  have h3 : ∑ Q ∈ F, N Q * r Q ^ 3 ≤ 6 * I4 := (Finset.sum_le_sum fun Q _ => mul_le_mul_of_nonneg_right (hNv Q) (pow_nonneg (hr0 Q).le _)).trans (sum_vp x₀)
  have h4 : ∑ Q ∈ F, N Q * r Q ^ (3 - 2 * s.D.Δ) ≤ κ * ∑ Q ∈ F.filter (nr s x₀ d), vp (tJ s) x₀ (ct s.L Q) + 6 * I4 / κ := by
    have h5 : ∀ Q ∈ F, N Q * r Q ^ (3 - 2 * s.D.Δ) ≤ κ * N Q + κ⁻¹ * (N Q * r Q ^ 3) := fun Q hQ => by
      have h6 : r Q ^ (3 - 2 * s.D.Δ) ≤ r Q ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (hr0 Q) (hr1 Q hQ) (by linarith)
      have h7 : (r Q ^ (3 / 2 : ℝ)) ^ 2 = r Q ^ 3 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (hr0 Q).le, ← Real.rpow_natCast]; norm_num
      set z := r Q ^ (3 / 2 : ℝ)
      have h8 : z ≤ κ + κ⁻¹ * z ^ 2 := by
        have h9 : 0 ≤ (κ - z) ^ 2 / κ := by positivity
        have h10 : (κ - z) ^ 2 / κ = κ - 2 * z + κ⁻¹ * z ^ 2 := by field_simp; ring
        have h11 : 0 ≤ z := Real.rpow_nonneg (hr0 Q).le _
        linarith
      calc _ ≤ N Q * (κ + κ⁻¹ * z ^ 2) := mul_le_mul_of_nonneg_left (h6.trans h8) (hN0 Q)
        _ = _ := by rw [h7]; ring
    refine (Finset.sum_le_sum h5).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_filter]
    refine add_le_add le_rfl ?_
    rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have hcU := cU_nonneg hS
  have h0 : 0 ≤ ∑ Q ∈ F, N Q * r Q ^ (3 - s.D.Δ) := Finset.sum_nonneg fun Q _ => mul_nonneg (hN0 Q) (Real.rpow_nonneg (hr0 Q).le _)
  have h0' : 0 ≤ ∑ Q ∈ F, N Q * r Q ^ (3 - 2 * s.D.Δ) := Finset.sum_nonneg fun Q _ => mul_nonneg (hN0 Q) (Real.rpow_nonneg (hr0 Q).le _)
  have h6 : Ut v b (GT s x₀ d Cg) σ ≤ cU v * (40 * cSm s * Cg) * ∑ Q ∈ F, N Q * r Q ^ (3 - s.D.Δ) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 hcU
  calc _ ≤ (cU v * (40 * cSm s * Cg) * ∑ Q ∈ F, N Q * r Q ^ (3 - s.D.Δ)) ^ 2 := pow_le_pow_left₀ (Ut_nonneg hS (GT_nonneg hC.le) σ) h6 2
    _ = (cU v * (40 * cSm s * Cg)) ^ 2 * (∑ Q ∈ F, N Q * r Q ^ (3 - s.D.Δ)) ^ 2 := by ring
    _ ≤ (cU v * (40 * cSm s * Cg)) ^ 2 * ((6 * I4) * (κ * ∑ Q ∈ F.filter (nr s x₀ d), vp (tJ s) x₀ (ct s.L Q) + 6 * I4 / κ)) :=
      mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul h3 h4 h0' (by positivity))) (sq_nonneg _)
    _ = _ := by ring

end

end FC

end Flow

end ConformalPhi4
