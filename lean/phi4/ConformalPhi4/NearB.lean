/-
引理 15.12，近处：测试函数的权 `ϖ` 与各个求和。
-/
import ConformalPhi4.NearA

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

/-- 权。 -/
noncomputable def vp (t : ℝ) (x₀ y : E3) : ℝ := ((1 + ‖y - x₀‖ / t) ^ 4)⁻¹

lemma vp_pos {t : ℝ} (ht : 0 < t) (x₀ y : E3) : 0 < vp t x₀ y := by unfold vp; positivity
lemma vp_le {t : ℝ} (ht : 0 < t) (x₀ y : E3) : vp t x₀ y ≤ 1 := by
  have : 0 ≤ ‖y - x₀‖ / t := by positivity
  unfold vp; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))

/-- 相近的点处权相近。 -/
lemma vp_near {t : ℝ} (ht : 0 < t) {x₀ y y' : E3} {a : ℝ} (ha : 0 ≤ a) (h : ‖y - y'‖ ≤ a * t) : vp t x₀ y ≤ (1 + a) ^ 4 * vp t x₀ y' := by
  have h1 : ‖y' - x₀‖ / t ≤ ‖y - x₀‖ / t + a := by
    rw [div_add' _ _ _ ht.ne', div_le_div_iff_of_pos_right ht]
    have := norm_sub_le_norm_sub_add_norm_sub y' y x₀
    rw [norm_sub_rev y' y] at this; linarith
  have h0 : 0 ≤ ‖y - x₀‖ / t := by positivity
  have h0' : 0 ≤ ‖y' - x₀‖ / t := by positivity
  unfold vp
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) 4

/-- `∫ (1+‖x‖)^{-4}`。 -/
noncomputable def I4 : ℝ := ∫ x : E3, ((1 + ‖x‖) ^ 4)⁻¹

lemma I4_int : Integrable (fun x : E3 => ((1 + ‖x‖) ^ 4)⁻¹) volume := by
  have h := integrable_one_add_norm (E := E3) (μ := volume) (r := 4) (by rw [fr3]; norm_num)
  refine h.congr (ae_of_all _ fun x => ?_)
  show (1 + ‖x‖) ^ (-(4 : ℝ)) = _
  rw [Real.rpow_neg (by positivity), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

lemma I4_nonneg : 0 ≤ I4 := integral_nonneg fun _ => by positivity

lemma vp_int {t : ℝ} (ht : 0 < t) (x₀ : E3) : Integrable (vp t x₀) volume := by
  have h1 := (I4_int.comp_smul (inv_ne_zero ht.ne')).comp_sub_right x₀
  refine h1.congr (ae_of_all _ fun y => ?_)
  show ((1 + ‖t⁻¹ • (y - x₀)‖) ^ 4)⁻¹ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht), vp, div_eq_inv_mul]

lemma vp_val {t : ℝ} (ht : 0 < t) (x₀ : E3) : ∫ y, vp t x₀ y = t ^ 3 * I4 := by
  have h1 : ∀ y, vp t x₀ y = (fun z : E3 => ((1 + ‖t⁻¹ • z‖) ^ 4)⁻¹) (y - x₀) := fun y => by
    simp only []; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht), vp, div_eq_inv_mul]
  simp only [h1]
  rw [integral_sub_right_eq_self (fun z : E3 => ((1 + ‖t⁻¹ • z‖) ^ 4)⁻¹) x₀, Measure.integral_comp_smul (volume : Measure E3) (fun z : E3 => ((1 + ‖z‖) ^ 4)⁻¹) t⁻¹, fr3, smul_eq_mul,
    inv_pow, inv_inv, abs_of_pos (by positivity)]; rfl

open Classical in
section

variable {s : SD} {b : Sm} {S : Strat (s.alg b).C} {σ : (s.alg b).C → Yc}

/-- 最粗的尺度。 -/
noncomputable def tJ (s : SD) : ℝ := (s.L : ℝ) ^ s.J

lemma tJ_pos : 0 < tJ s := s.t0
lemma tJ_one : 1 ≤ tJ s := one_le_pow₀ s.L1.le
lemma lev_tJ {Q : Blk} (h : Q.lev ≤ s.J) : (s.L : ℝ) ^ Q.lev ≤ tJ s := pow_le_pow_right₀ s.L1.le h

lemma ct_dist {Q : Blk} {x : E3} (h : x ∈ Cq s.L Q) : ‖x - (ct s.L Q : E3)‖ ≤ (s.L : ℝ) ^ Q.lev / 2 :=
  (pi_norm_le_iff_of_nonneg (by have := s.L0; positivity)).2 fun k => by rw [Pi.sub_apply, Real.norm_eq_abs]; exact h k

/-- `Σ_Q ϖ_Q (L^k/t)³ ≤ C`。 -/
theorem sum_vp (x₀ : E3) : ∑ Q ∈ fin' S σ, vp (tJ s) x₀ (ct s.L Q) * ((s.L : ℝ) ^ Q.lev / tJ s) ^ 3 ≤ 6 * I4 := by
  have ht := tJ_pos (s := s)
  have hv := vp_int ht x₀
  have h1 : ∀ Q ∈ fin' S σ, vp (tJ s) x₀ (ct s.L Q) * ((s.L : ℝ) ^ Q.lev / tJ s) ^ 3 ≤ 6 * (tJ s ^ 3)⁻¹ * ∫ x in Qh s.L Q, vp (tJ s) x₀ x := fun Q hQ => by
    have hq : (0 : ℝ) < (s.L : ℝ) ^ Q.lev := by have := s.L0; positivity
    have hl := lev_tJ (mem_fin'.1 hQ).1
    have h2 : ∀ x ∈ Qh s.L Q, vp (tJ s) x₀ (ct s.L Q) / 6 ≤ vp (tJ s) x₀ x := fun x hx => by
      have h3 := vp_near ht (x₀ := x₀) (y := (ct s.L Q : E3)) (y' := x) (a := 1 / 2) (by norm_num) (by
        rw [norm_sub_rev]; exact (ct_dist (show x ∈ Cq s.L Q from fun k => Qh_dist hx k)).trans (by linarith))
      have h4 := (vp_pos ht x₀ x).le
      have : (1 + 1 / 2 : ℝ) ^ 4 ≤ 6 := by norm_num
      rw [div_le_iff₀ (by norm_num)]
      nlinarith
    have hvol : volume.real (Qh s.L Q) = ((s.L : ℝ) ^ Q.lev) ^ 3 := by
      rw [Measure.real, CD.Qh_vol s.odd.pos, ENNReal.toReal_ofReal (by positivity)]
    have h5 : vp (tJ s) x₀ (ct s.L Q) / 6 * ((s.L : ℝ) ^ Q.lev) ^ 3 ≤ ∫ x in Qh s.L Q, vp (tJ s) x₀ x := by
      rw [← hvol, mul_comm, ← smul_eq_mul, ← setIntegral_const]
      exact setIntegral_mono_on (integrableOn_const (by rw [CD.Qh_vol s.odd.pos]; exact ENNReal.ofReal_ne_top)) hv.integrableOn (Qh_meas Q) h2
    calc _ = 6 * (tJ s ^ 3)⁻¹ * (vp (tJ s) x₀ (ct s.L Q) / 6 * ((s.L : ℝ) ^ Q.lev) ^ 3) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum, ← integral_biUnion_finset _ (fun Q _ => Qh_meas Q) (fun Q hQ Q' hQ' hne => Set.disjoint_left.2 fun x h h' => hne (fin_disj hQ hQ' h h')) fun Q _ => hv.integrableOn]
  have h6 : ∫ x in ⋃ Q ∈ fin' S σ, Qh s.L Q, vp (tJ s) x₀ x ≤ tJ s ^ 3 * I4 := by
    rw [← vp_val ht x₀]; exact setIntegral_le_integral hv (ae_of_all _ fun x => (vp_pos ht x₀ x).le)
  calc _ ≤ 6 * (tJ s ^ 3)⁻¹ * (tJ s ^ 3 * I4) := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = _ := by field_simp

/-- 测试函数。 -/
structure TF (s : SD) (g : Sm) (x₀ : E3) (d Cg : ℝ) : Prop where
  cs : Cs g
  C0 : 0 < Cg
  supp : ∀ y : E3, d < ‖y - x₀‖ → (g : E3 → ℝ) y = 0
  bd : ∀ l : List (Fin 3), l.length ≤ s.N → ∀ y : E3, |(pw l g : E3 → ℝ) y| ≤ Cg * tJ s ^ (s.D.Δ - 3) * (tJ s)⁻¹ ^ l.length * vp (tJ s) x₀ y

variable {g : Sm} {x₀ : E3} {d Cg : ℝ}

/-- 终块附近的界。 -/
noncomputable def GT (s : SD) (x₀ : E3) (d Cg : ℝ) (Q : Blk) : ℝ := if ‖(ct s.L Q : E3) - x₀‖ ≤ d + 2 * tJ s then 40 * Cg * tJ s ^ (s.D.Δ - 3) * vp (tJ s) x₀ (ct s.L Q) else 0

lemma GT_nonneg (hC : 0 ≤ Cg) (Q : Blk) : 0 ≤ GT s x₀ d Cg Q := by
  have := tJ_pos (s := s); have := vp_pos (tJ_pos (s := s)) x₀ (ct s.L Q)
  unfold GT; split_ifs <;> positivity

lemma TF.GQ (T : TF s g x₀ d Cg) {Q : Blk} (hQ : Q.lev ≤ s.J) {x : E3} (hx : x ∈ Cq s.L Q) {l : List (Fin 3)} (hl : l.length ≤ s.N) {y : E3} (hy : ‖y - x‖ ≤ (s.L : ℝ) ^ Q.lev) :
    |(pw l g : E3 → ℝ) y| ≤ GT s x₀ d Cg Q * (((s.L : ℝ) ^ Q.lev)⁻¹) ^ l.length := by
  have ht := tJ_pos (s := s); have hC := T.C0.le
  have hq : (0 : ℝ) < (s.L : ℝ) ^ Q.lev := by have := s.L0; positivity
  have hle := lev_tJ hQ
  have h1 : ‖y - (ct s.L Q : E3)‖ ≤ 3 / 2 * tJ s := by
    have h2 := norm_sub_le_norm_sub_add_norm_sub y x (ct s.L Q : E3)
    have h3 := ct_dist hx
    linarith
  unfold GT
  split_ifs with h
  · refine (T.bd l hl y).trans ?_
    have h2 := vp_near ht (x₀ := x₀) (a := 3 / 2) (by norm_num) h1
    have h3 := (vp_pos ht x₀ (ct s.L Q)).le
    have h4 : (1 + 3 / 2 : ℝ) ^ 4 ≤ 40 := by norm_num
    have h5 : vp (tJ s) x₀ y ≤ 40 * vp (tJ s) x₀ (ct s.L Q) := h2.trans (mul_le_mul_of_nonneg_right h4 h3)
    have h6 : (tJ s)⁻¹ ^ l.length ≤ ((s.L : ℝ) ^ Q.lev)⁻¹ ^ l.length := pow_le_pow_left₀ (by positivity) (inv_anti₀ hq hle) _
    calc _ ≤ Cg * tJ s ^ (s.D.Δ - 3) * ((s.L : ℝ) ^ Q.lev)⁻¹ ^ l.length * (40 * vp (tJ s) x₀ (ct s.L Q)) := mul_le_mul (mul_le_mul_of_nonneg_left h6 (by positivity)) h5 (vp_pos ht x₀ y).le (by positivity)
      _ = _ := by ring
  · have h2 : d < ‖y - x₀‖ := by
      have h3 := norm_sub_le_norm_sub_add_norm_sub (ct s.L Q : E3) y x₀
      rw [norm_sub_rev (ct s.L Q : E3) y] at h3
      push Not at h; linarith
    have hU : IsOpen {y : E3 | d < ‖y - x₀‖} := isOpen_lt continuous_const (by fun_prop)
    rw [pw_loc hU (f := g) (fun w hw => T.supp w hw) l y h2, abs_zero, zero_mul]

lemma TF.GQ' (T : TF s g x₀ d Cg) : FC.GQ s s.Cl g (GT s x₀ d Cg) := ⟨GT_nonneg T.C0.le, fun Q hQ _ _ hx _ hl _ hy => T.GQ (s.mem_Cl.1 hQ).1 hx hl hy⟩

end

end FC

end Flow

end ConformalPhi4
