import ConformalQFT.ShellMass

/-! Finite propagation of the cosine polynomials on the lattice. Multiplying
by the cosine of the angle only adds nearest neighbours. -/
open MeasureTheory Set Filter Topology
open scoped Real
namespace ConformalQFT.Lattice.Shell
open ConformalPhi4
noncomputable section
set_option maxHeartbeats 1200000

def wave (n : ℕ) (p : R3) := Real.cos (n * angle (symbol p))

lemma wave_continuous (n : ℕ) : Continuous (wave n) := by
  have h := symbol_continuous
  unfold wave angle
  fun_prop

lemma harm_pair (z : Site) (i : Fin 3) (p : R3) :
    harmonic (z+axis i) p + harmonic (z-axis i) p = 2*Real.cos (p i) * harmonic z p := by
  simp only [harmonic,Pi.add_apply,Pi.sub_apply,Int.cast_add,Int.cast_sub,
    mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,axis_phase,
    Real.cos_add, Real.cos_sub]
  ring

lemma add_step (z : Site) (p : R3) :
    wave 1 p * harmonic z p = (13/16) * harmonic z p +
      (1/32) * ∑ i, (harmonic (z+axis i) p + harmonic (z-axis i) p) := by
  rw [wave,Nat.cast_one,one_mul,cos_angle (symbol_bounds p)]
  simp only [harm_pair,symbol,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.sum_mul,← Finset.mul_sum]
  norm_num
  ring

lemma distance_step (z : Site) (i : Fin 3) :
    distance z ≤ distance (z+axis i) + 1 ∧ distance z ≤ distance (z-axis i) + 1 := by
  have h (w : Site) (hw : ∀ j, (z j).natAbs ≤ (w j).natAbs + if i = j then 1 else 0) :
      distance z ≤ distance w + 1 := by
    simpa only [distance,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true] using
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => hw j)
  constructor <;> apply h <;> intro j <;> by_cases he : i = j
  all_goals first | (subst j; simp [axis]; omega) | simp [axis,he,Ne.symm he]

lemma propagate {f : R3 → ℝ} (hc : Continuous f) {n : ℕ}
    (h : ∀ z, n < distance z → (∫ p in zone, f p * harmonic z p) = 0)
    (z : Site) (hz : n+1 < distance z) :
    (∫ p in zone, f p * (wave 1 p * harmonic z p)) = 0 := by
  have hi (w) : IntegrableOn (fun p => f p * harmonic w p) zone :=
    (hc.mul (harmonic_continuous _)).continuousOn.integrableOn_compact zone_compact
  let H (i : Fin 3) (p) := f p * harmonic (z+axis i) p + f p * harmonic (z-axis i) p
  have hm (i) : IntegrableOn (H i) zone := (hi _).add (hi _)
  have he (i) : (∫ p in zone, H i p) = 0 := by
    obtain ⟨hp,hn⟩ := distance_step z i
    unfold H
    rw [integral_add (hi _) (hi _),h _ (by omega),h _ (by omega),zero_add]
  have heq (p) : f p * (wave 1 p * harmonic z p) =
      (13/16) * (f p * harmonic z p) + (1/32) * ∑ i, H i p := by
    rw [add_step,mul_add,mul_left_comm (f p) (13/16),mul_left_comm (f p) (1/32),
      Finset.mul_sum]
    simp only [H,mul_add]
  simp_rw [heq]
  rw [integral_add ((hi z).const_mul _) ((integrable_finsetSum _ fun i _ =>
    hm i).const_mul _),integral_const_mul,integral_const_mul,
    integral_finsetSum _ fun i _ => hm i, h z (by omega)]
  simp [he]

lemma wave_recurrence (n : ℕ) (p : R3) :
    wave (n+2) p = 2 * wave (n+1) p * wave 1 p - wave n p := by
  let t := angle (symbol p)
  have h : (↑(n+2:ℕ) : ℝ) * t = (↑(n+1:ℕ) : ℝ) * t + t := by push_cast; ring
  have h' : (n:ℝ) * t = (↑(n+1:ℕ) : ℝ) * t - t := by push_cast; ring
  unfold wave
  change Real.cos (_ * t) = 2 * Real.cos (_ * t) * Real.cos (_ * t) - Real.cos (_ * t)
  rw [h,h',Nat.cast_one,one_mul,Real.cos_add,Real.cos_sub]
  ring

theorem wave_range (n : ℕ) (z : Site) (hz : n < distance z) :
    (∫ p in zone, wave n p * harmonic z p) = 0 := by
  have hi (n : ℕ) (g : R3 → ℝ) (hg : Continuous g) :
      IntegrableOn (fun p => wave n p * g p) zone :=
    ((wave_continuous n).mul hg).continuousOn.integrableOn_compact zone_compact
  induction n using Nat.twoStepInduction generalizing z with
  | zero =>
    have hn : z ≠ 0 := by rintro rfl; simp [distance] at hz
    simpa [wave] using (integral_harmonic z).trans (if_neg hn)
  | one =>
    have h0 (x : Site) (hx : 0 < distance x) : (∫ p in zone, (1:ℝ) * harmonic x p) = 0 := by
      have hn : x ≠ 0 := by rintro rfl; simp [distance] at hx
      simp [integral_harmonic,hn]
    simpa only [one_mul] using propagate continuous_const h0 z hz
  | more n h₀ h₁ =>
    have h := propagate (wave_continuous _) h₁ z hz
    have hl := hi (n+1) (fun p => wave 1 p * harmonic z p)
      ((wave_continuous 1).mul (harmonic_continuous _))
    have hr := hi n _ (harmonic_continuous z)
    simp_rw [wave_recurrence n,sub_mul,mul_assoc]
    rw [integral_sub (Integrable.const_mul hl _) hr,integral_const_mul,h,h₀ z (by omega)]
    ring

theorem cos_range (j : ℤ) (z : Site) (hz : j.natAbs < distance z) :
    (∫ p in zone, Real.cos ((j:ℝ) * angle (symbol p)) * harmonic z p) = 0 := by
  have he (p) : Real.cos ((j:ℝ) * angle (symbol p)) = wave j.natAbs p := by
    rw [wave,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,abs_eq_max_neg]
    rcases le_total (j:ℝ) (-j) with h|h
    · rw [max_eq_right h,neg_mul,Real.cos_neg]
    · rw [max_eq_left h]
  simp_rw [he]
  exact wave_range _ _ hz

theorem slice_range {F : ℝ → ℝ} {ℓ η : ℝ}
    (hexp : ∃ a : ℤ → ℝ, ∀ x : ℝ, slice F ℓ x η =
      ∑ j ∈ Finset.Icc (- (⌊ℓ/32⌋₊ : ℤ)) (⌊ℓ/32⌋₊ : ℤ), a j * Real.cos ((j:ℝ) * angle x))
    (z : Site) (hz : ℓ/32 < distance z) (hℓ : 0 ≤ ℓ) :
    (∫ p in zone, slice F ℓ (symbol p) η * harmonic z p) = 0 := by
  obtain ⟨a,ha⟩ := hexp
  have hd : ⌊ℓ/32⌋₊ < distance z := (Nat.floor_lt (by positivity)).mpr hz
  simp_rw [ha,Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun j hj => ?_
    rw [integral_const_mul, cos_range j z (by rw [Finset.mem_Icc] at hj; omega),mul_zero]
  intro j _
  have hc : Continuous (fun p => angle (symbol p)) := by
    have := symbol_continuous
    unfold angle; fun_prop
  exact (continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul hc)).mul
    (harmonic_continuous z))
    ).continuousOn.integrableOn_compact zone_compact

end
end ConformalQFT.Lattice.Shell
