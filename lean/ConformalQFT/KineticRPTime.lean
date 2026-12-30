import ConformalQFT.Kinetic

/-! The time Fourier coefficients of a massive lattice resolvent.
The bounded solution of the second-order recurrence is a geometric progression. -/

namespace ConformalQFT.Lattice.TimeResolvent
open Set MeasureTheory
open scoped Real
noncomputable section

private lemma root {b : ℝ} (hb : 2 < b) :
    ∃ q ∈ Ioo (0 : ℝ) 1, b*q = 1 + q^2 := by
  let P (u : ℝ) := u^2 - b*u + 1
  have hP : Continuous P := by unfold P; fun_prop
  have h0 : 0 < P 0 := by simp [P]
  have h1 : P 1 < 0 := by unfold P; linarith
  obtain ⟨q, hq, h⟩ := intermediate_value_Icc' zero_le_one hP.continuousOn
    (show (0 : ℝ) ∈ Icc (P 1) (P 0) from ⟨h1.le, h0.le⟩)
  refine ⟨q, ⟨lt_of_le_of_ne hq.1 ?_, lt_of_le_of_ne hq.2 ?_⟩, ?_⟩
  · rintro rfl
    exact h0.ne h.symm
  · rintro rfl
    exact h1.ne h
  · unfold P at h
    linarith

private lemma geometric {b q M : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (he : b*q = 1 + q^2)
    (F : ℕ → ℝ) (hb : ∀ n, |F n| ≤ M)
    (hrec : ∀ n, b * F (n+1) = F n + F (n+2)) (n : ℕ) :
    F n = q^n * F 0 := by
  let d := fun k => |F (k+1) - q * F k|
  have hbd : BddAbove (range d) := by
    refine ⟨M + q*M, ?_⟩
    rintro _ ⟨k, rfl⟩
    refine (abs_sub _ _).trans (add_le_add (hb _) ?_)
    rw [abs_mul, abs_of_pos hq.1]
    exact mul_le_mul_of_nonneg_left (hb _) hq.1.le
  have step (k : ℕ) : d k = q * d (k+1) := by
    have h : F (k+1) - q * F k = q * (F (k+2) - q * F (k+1)) := by
      linear_combination q * hrec k - F (k+1) * he
    unfold d
    rw [h, abs_mul, abs_of_pos hq.1]
  have hsup : sSup (range d) ≤ q * sSup (range d) := by
    refine csSup_le (range_nonempty d) ?_
    rintro _ ⟨k, rfl⟩
    rw [step]
    exact mul_le_mul_of_nonneg_left (le_csSup hbd (mem_range_self _)) hq.1.le
  have hzero : sSup (range d) ≤ 0 := by
    by_contra! h
    exact (mul_lt_of_lt_one_left h hq.2).not_ge hsup
  have h (k : ℕ) : F (k+1) = q * F k :=
    sub_eq_zero.mp (abs_nonpos_iff.mp ((le_csSup hbd (mem_range_self k)).trans hzero))
  induction n with
  | zero => simp
  | succ n ih => rw [h, ih, pow_succ']; ring

private lemma oscillation (d : ℝ) (n : ℕ) (hn : n ≠ 0) :
    (∫ t in Icc (-π) π, Real.cos (d - n*t)) = 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn : (n : ℝ) ≠ 0)
  rw [mul_zero, intervalIntegral.mul_integral_comp_sub_mul, integral_cos, mul_neg, sub_neg_eq_add,
    Real.sin_add, Real.sin_sub, Real.sin_nat_mul_pi]
  ring

def mode (b d : ℝ) (n : ℕ) (t : ℝ) := (b - 2 * Real.cos t)⁻¹ * Real.cos (d - n*t)

private lemma denom_pos {b : ℝ} (hb : 2 < b) (t : ℝ) : 0 < b - 2 * Real.cos t :=
  by linarith [Real.cos_le_one t]

private lemma mode_integrable {b : ℝ} (hb : 2 < b) (d : ℝ) (n : ℕ) :
    IntegrableOn (mode b d n) (Icc (-π) π) := by
  have h : Continuous (mode b d n) := by
    unfold mode
    fun_prop (disch := exact fun t => (denom_pos hb t).ne')
  exact h.continuousOn.integrableOn_compact isCompact_Icc

private lemma recurrence {b : ℝ} (hb : 2 < b) (d : ℝ) (n : ℕ) :
    b * (∫ t in Icc (-π) π, mode b d (n+1) t) =
      (∫ t in Icc (-π) π, mode b d n t) + ∫ t in Icc (-π) π, mode b d (n+2) t := by
  have h (t : ℝ) : b * mode b d (n+1) t =
      (mode b d n t + mode b d (n+2) t) + Real.cos (d - (↑(n+1 : ℕ) : ℝ)*t) := by
    let v := d - (↑(n+1 : ℕ) : ℝ)*t
    have e₁ : d - n*t = v + t := by unfold v; push_cast; ring
    have e₂ : d - (↑(n+2 : ℕ) : ℝ)*t = v - t := by unfold v; push_cast; ring
    unfold mode
    rw [e₁, e₂, Real.cos_add v t, Real.cos_sub v t]
    have hne := (denom_pos hb t).ne'
    unfold v
    field_simp
    ring
  have hi : IntegrableOn (fun t => Real.cos (d - (↑(n+1 : ℕ) : ℝ)*t)) (Icc (-π) π) :=
    (show Continuous _ by fun_prop).continuousOn.integrableOn_compact isCompact_Icc
  rw [← integral_const_mul, ← integral_add (mode_integrable hb d n) (mode_integrable hb d (n+2))]
  simp_rw [h]
  have hj : IntegrableOn (fun t => mode b d n t + mode b d (n+2) t) (Icc (-π) π) :=
    (mode_integrable hb d n).add (mode_integrable hb d (n+2))
  rw [integral_add hj hi,
    oscillation _ _ (Nat.succ_ne_zero _), add_zero]

/-- The time integral across the plane splits as `q^(n₁+n₂)` times a
nonnegative constant and the cosine of the transverse phase difference. -/
lemma coefficients {b : ℝ} (hb : 2 < b) :
    ∃ q M : ℝ, 0 ≤ M ∧ ∀ d : ℝ, ∀ n : ℕ,
      (∫ t in Icc (-π) π, mode b d n t) = q^n * (M * Real.cos d) := by
  obtain ⟨q, hq, he⟩ := root hb
  let G := fun t => (b - 2 * Real.cos t)⁻¹
  have hi : IntegrableOn G (Icc (-π) π) := by
    have hc : Continuous G := by unfold G; fun_prop (disch := exact fun t => (denom_pos hb t).ne')
    exact hc.continuousOn.integrableOn_compact isCompact_Icc
  have hG (t) : 0 ≤ G t := (inv_pos.mpr (denom_pos hb t)).le
  refine ⟨q, ∫ t in Icc (-π) π, G t, integral_nonneg hG, fun d n => ?_⟩
  have hbd (k : ℕ) : |∫ t in Icc (-π) π, mode b d k t| ≤ ∫ t in Icc (-π) π, G t := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hi (ae_of_all _ fun t => ?_)
    change ‖G t * Real.cos (d - k*t)‖ ≤ G t
    rw [norm_mul, Real.norm_of_nonneg (hG _), Real.norm_eq_abs]
    exact mul_le_of_le_one_right (hG _) (Real.abs_cos_le_one _)
  rw [geometric hq he (fun k => ∫ t in Icc (-π) π, mode b d k t) hbd (recurrence hb d) n]
  simp only [mode, Nat.cast_zero, zero_mul, sub_zero, integral_mul_const, G]

end
end ConformalQFT.Lattice.TimeResolvent
