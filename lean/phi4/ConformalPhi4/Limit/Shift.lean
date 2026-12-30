import ConformalPhi4.Limit.Input

/-! §4 (4.1) 右端的平移场。对任意 0 < a ≤ b 先估计频带质量。
导数全落在检验函数上，故尾界只读同一阶导数。 -/
open MeasureTheory Filter Topology Set
open scoped ContDiff SchwartzMap
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS

variable (D : DCutoff) {Δ a b c : ℝ} (hd : 1 ≤ 2*Δ) (ha : 0 < a) (hab : a ≤ b)

def raw (f : Test) : Sm := ⟨f ∘ euclid, (f.smooth ⊤).comp euclid.contDiff⟩

lemma raw_compact {f : Test} (hf : HasCompactSupport f) : Cs (raw f) :=
  hf.comp_homeomorph euclid.toHomeomorph

def slice : Sm :=
  scl (b^(2*Δ)) b (D.shellIntegral hd (inv_nonneg.mpr
    (zero_le_one.trans ((one_le_div ha).mpr hab))))

lemma slice_eq (x : E3) :
    (slice D hd ha hab : E3 → ℝ) x = D.P Δ a b (euclid x) := by
  have hb := ha.trans_le hab
  have hl := (one_le_div ha).mpr hab
  rw [slice,scl_apply,D.shell_value _ _ (inv_le_one_of_one_le₀ hl),map_smul]
  have h := Cov141.PU_scale (p := 2*Δ) (u := D.u) (inv_pos.mpr hb)
    (inv_nonneg.mpr (zero_le_one.trans hl)) (inv_le_one_of_one_le₀ hl) (euclid x)
  rw [inv_inv,Real.inv_rpow hb.le,Real.rpow_neg hb.le,inv_inv,
    show (b/a)⁻¹ / b⁻¹ = a by field_simp,one_div,inv_inv] at h
  exact h

include ha hab in
lemma slice_zero (x : R3) (hx : 1 ≤ a * ‖x‖) : D.P Δ a b x = 0 := by
  rw [DCutoff.P,Cov141.PU,intervalIntegral.integral_of_le hab]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  change t^(2*Δ-1) * D.u (t • x) = 0
  rw [D.u_support _ ?_,mul_zero]
  rw [norm_smul,Real.norm_of_nonneg (ha.trans ht.1).le]
  exact hx.trans (mul_le_mul_of_nonneg_right ht.1.le (norm_nonneg _))

lemma slice_compact : Cs (slice D hd ha hab) := by
  refine HasCompactSupport.intro (isCompact_closedBall 0 (1/a)) fun x hx => ?_
  rw [Metric.mem_closedBall,dist_zero_right,not_le] at hx
  rw [slice_eq]
  apply slice_zero D ha hab
  rw [mul_comm,← div_le_iff₀ ha]
  exact hx.le.trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    fun i => PiLp.norm_apply_le (euclid x) i)

theorem slice_mass (hΔ : 2*Δ ≤ 3/2) :
    (∫ x, |(slice D hd ha hab : E3 → ℝ) x|) ≤ D.massD [] * a^(2*Δ-3) := by
  have hb := ha.trans_le hab
  have hl := (one_le_div ha).mpr hab
  let F := D.shellIntegral hd (inv_nonneg.mpr (zero_le_one.trans hl))
  have hF : (∫ x, |(F : E3 → ℝ) x|) ≤ D.massD [] * (b/a)^(3-2*Δ) :=
    D.shell_mass hd hl hΔ
  simp only [slice,scl_apply,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hb (2*Δ))]
  rw [integral_const_mul, Measure.integral_comp_smul volume
    (fun x => |(F : E3 → ℝ) x|) b,show Module.finrank ℝ E3 = 3 by simp,
    abs_of_pos (inv_pos.mpr (pow_pos hb _)),smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF
    (by positivity)) (by positivity)).trans_eq ?_
  rw [Real.div_rpow hb.le ha.le,← Real.rpow_natCast (x := b) (n := 3),
    ← Real.rpow_neg hb.le, div_eq_mul_inv,← Real.rpow_neg ha.le,
    show -(3-2*Δ) = 2*Δ-3 by ring]
  have he : b^(2*Δ)*b^(-(↑(3:ℕ):ℝ))*b^(3-2*Δ) = 1 := by
    rw [← Real.rpow_add hb,← Real.rpow_add hb]
    push_cast; ring_nf; simp
  calc
    _ = (b^(2*Δ)*b^(-(↑(3:ℕ):ℝ))*b^(3-2*Δ)) * (D.massD [] * a^(2*Δ-3)) := by ring
    _ = _ := by rw [he,one_mul]

def smear (f : Test) : Sm := cvl (slice D hd ha hab) (raw f)

lemma smear_eq (f : Test) (x : E3) :
    (smear D hd ha hab f : E3 → ℝ) x = ∫ y, D.P Δ a b (euclid x - y) * f y := by
  rw [smear,cvl_apply' (slice_compact D hd ha hab),← int_R3]
  exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [slice_eq,map_sub]; rfl)

theorem smear_bound (hΔ : 2*Δ ≤ 3/2) {f : Test} (l : List (Fin 3)) {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ x, |(pw l (raw f) : E3 → ℝ) x| ≤ M) (x : E3) :
    |(pw l (smear D hd ha hab f) : E3 → ℝ) x| ≤ D.massD [] * a^(2*Δ-3) * M := by
  have hc := slice_compact D hd ha hab
  rw [smear,pw_cvl_right hc]
  exact (cvl_bd hc (fun z _ => hf (x-z))).trans
    (mul_le_mul_of_nonneg_right (slice_mass D hd ha hab hΔ) hM)

lemma smear_add (hbc : b ≤ c) (f : Test) :
    smear D hd ha hab f + smear D hd (ha.trans_le hab) hbc f =
      smear D hd ha (hab.trans hbc) f := by
  ext x
  change (smear _ _ _ _ _ : E3 → ℝ) x + (smear _ _ _ _ _ : E3 → ℝ) x = _
  simp only [smear,cvl_apply (slice_compact D hd _ _)]
  rw [← integral_add (cvl_int (slice_compact D hd ha hab) x)
    (cvl_int (slice_compact D hd (ha.trans_le hab) hbc) x)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [← add_mul,slice_eq,DCutoff.P,Cov141.PU_add hd D.u_cont]

variable {L : ℕ} (hl : 1 ≤ (L:ℝ))

def H (n : ℕ) (f : Test) : Sm := smear D hd zero_lt_one (one_le_pow₀ hl (n := n)) f

theorem H_shift (n : ℕ) (f : Test) : IsShift D Δ ((L:ℝ)^n) f (H D hd hl n f) :=
  smear_eq D hd zero_lt_one (one_le_pow₀ hl) f

theorem H_support (n : ℕ) (f : Test) {x : E3} (hx : (H D hd hl n f : E3 → ℝ) x ≠ 0) :
    ∃ y ∈ tsupport f, dist (euclid x) y ≤ 1 := by
  by_contra! h
  apply hx
  rw [H_shift D hd hl n f x]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : f y = 0
  · exact mul_eq_zero_of_right _ hy
  have he := h y (subset_tsupport f hy)
  rw [dist_eq_norm] at he
  exact mul_eq_zero_of_left (slice_zero D zero_lt_one (one_le_pow₀ hl) _ (by simpa using he.le)) _

theorem H_bound (hΔ : 2*Δ ≤ 3/2) (n : ℕ) {f : Test} (l : List (Fin 3)) {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ x, |(pw l (raw f) : E3 → ℝ) x| ≤ M) (x : E3) :
    |(pw l (H D hd hl n f) : E3 → ℝ) x| ≤ D.massD [] * M := by
  simpa only [H,Real.one_rpow,mul_one] using
    smear_bound D hd zero_lt_one (one_le_pow₀ hl (n := n)) hΔ l hM hf x

theorem H_tail (hΔ : 2*Δ ≤ 3/2) {n k : ℕ} (hn : n ≤ k) {f : Test} (l : List (Fin 3))
    {M : ℝ} (hM : 0 ≤ M) (hf : ∀ x, |(pw l (raw f) : E3 → ℝ) x| ≤ M) (x : E3) :
    |(pw l (H D hd hl k f - H D hd hl n f) : E3 → ℝ) x| ≤
      D.massD [] * ((L:ℝ)^n)^(2*Δ-3) * M := by
  have he := smear_add D hd zero_lt_one (one_le_pow₀ hl (n := n))
    (pow_le_pow_right₀ hl hn) f
  rw [H,H,← he,add_sub_cancel_left]
  exact smear_bound D hd _ _ hΔ l hM hf x

end
end ConformalPhi4.Limit
