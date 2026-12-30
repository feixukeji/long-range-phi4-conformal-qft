import ConformalQFT.KineticZone

/-! The Fourier coefficients of the lazy nearest-neighbor walk. -/

namespace ConformalQFT.Lattice

open ConformalPhi4 MeasureTheory Set
open scoped Real

noncomputable section

def step (p : R3) := 1 - symbol p / 12

lemma step_bounds (p : R3) : step p ∈ Icc (0:ℝ) 1 := by
  unfold step
  constructor <;> linarith [(symbol_bounds p).1, (symbol_bounds p).2]

def walkMode (n : ℕ) (z : Site) (p : R3) := (step p)^n * harmonic z p

lemma walkMode_integrable (n : ℕ) (z : Site) : IntegrableOn (walkMode n z) zone :=
  (((continuous_const.sub (symbol_continuous.div_const 12)).pow n).mul
    (harmonic_continuous z)).continuousOn.integrableOn_compact zone_compact

def walk (n : ℕ) (z : Site) : ℝ := (∫ p in zone, walkMode n z p) / (2 * π)^3

@[simp] lemma walk_zero (z : Site) : walk 0 z = if z = 0 then 1 else 0 := by
  simp only [walk, walkMode, pow_zero, one_mul, integral_harmonic]
  split <;> simp [Real.pi_ne_zero]

private lemma pair_modes (n : ℕ) (z : Site) (i : Fin 3) (p : R3) :
    walkMode n (z + axis i) p + walkMode n (z - axis i) p =
      2 * Real.cos (p i) * walkMode n z p := by
  simp only [walkMode, harmonic, Pi.add_apply, Pi.sub_apply, Int.cast_add, Int.cast_sub,
    mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, axis_phase,
    Real.cos_add, Real.cos_sub]
  ring

private lemma walkMode_succ (n : ℕ) (z : Site) (p : R3) :
    walkMode (n+1) z p = (1/2) * walkMode n z p +
      (1/12) * ∑ i, (walkMode n (z + axis i) p + walkMode n (z - axis i) p) := by
  simp only [pair_modes, ← Finset.sum_mul, ← Finset.mul_sum]
  simp only [walkMode, pow_succ, step, symbol,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring

lemma walk_succ (n : ℕ) (z : Site) :
    walk (n+1) z = (1/2) * walk n z +
      (1/12) * ∑ i, (walk n (z + axis i) + walk n (z - axis i)) := by
  have hi (i : Fin 3) : IntegrableOn (fun p =>
      walkMode n (z + axis i) p + walkMode n (z - axis i) p) zone :=
    (walkMode_integrable n _).add (walkMode_integrable n _)
  simp only [walk, walkMode_succ]
  rw [integral_add (Integrable.const_mul (walkMode_integrable n z) _)
    (Integrable.const_mul (integrable_finsetSum _ fun i _ => hi i) _),
    integral_const_mul, integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]
  simp only [integral_add (walkMode_integrable n _) (walkMode_integrable n _),
    ← add_div, ← Finset.sum_div]
  ring

lemma walk_nonneg (n : ℕ) (z : Site) : 0 ≤ walk n z := by
  induction n generalizing z with
  | zero => rw [walk_zero]; split <;> norm_num
  | succ n ih =>
    rw [walk_succ]
    exact add_nonneg (mul_nonneg (by norm_num) (ih z)) (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun i _ => add_nonneg (ih _) (ih _)))

lemma walk_sum (n : ℕ) : HasSum (walk n) 1 := by
  induction n with
  | zero => exact (hasSum_ite_eq (0 : Site) (1:ℝ)).congr_fun walk_zero
  | succ n ih =>
    have hi (i : Fin 3) : HasSum (fun z => walk n (z + axis i) + walk n (z - axis i)) (1 + 1) :=
      ((Equiv.addRight (axis i)).hasSum_iff.mpr ih).add
        ((Equiv.subRight (axis i)).hasSum_iff.mpr ih)
    have ht := (ih.mul_left (1/2)).add
      ((hasSum_sum (s := Finset.univ) (fun i _ => hi i)).mul_left (1/12))
    norm_num at ht
    exact ht.congr_fun (walk_succ n)

private lemma nearer (z : Site) (hz : z ≠ 0) :
    ∃ i : Fin 3, distance (z + axis i) < distance z ∨ distance (z - axis i) < distance z := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  change z i ≠ 0 at hi
  refine ⟨i, ?_⟩
  rcases lt_or_gt_of_ne hi with h | h
  · left
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
    · by_cases hj : j = i <;> simp [axis, hj]
      omega
    · simp [axis]; omega
  · right
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
    · by_cases hj : j = i <;> simp [axis, hj]
      omega
    · simp [axis]; omega

/-- Every site is reached with positive probability after some positive number
of steps, including the origin because of the holding probability. -/
lemma walk_reaches (z : Site) : ∃ n : ℕ, 0 < walk (n+1) z := by
  induction z using WellFounded.induction (measure distance).wf with
  | h z ih =>
    by_cases hz : z = 0
    · subst z
      refine ⟨0, ?_⟩
      rw [walk_succ]
      exact add_pos_of_pos_of_nonneg (by simp)
        (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
          add_nonneg (walk_nonneg _ _) (walk_nonneg _ _)))
    obtain ⟨i, hi⟩ := nearer z hz
    have hpair : ∃ n : ℕ, 0 < walk (n+1) (z + axis i) + walk (n+1) (z - axis i) := by
      rcases hi with hi | hi
      · obtain ⟨n, hn⟩ := ih (z + axis i) hi
        exact ⟨n, add_pos_of_pos_of_nonneg hn (walk_nonneg _ _)⟩
      · obtain ⟨n, hn⟩ := ih (z - axis i) hi
        exact ⟨n, add_pos_of_nonneg_of_pos (walk_nonneg _ _) hn⟩
    obtain ⟨n, hn⟩ := hpair
    refine ⟨n+1, ?_⟩
    rw [walk_succ]
    refine add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (walk_nonneg _ _))
      (mul_pos (by norm_num) ?_)
    exact Finset.sum_pos' (fun _ _ => add_nonneg (walk_nonneg _ _) (walk_nonneg _ _))
      ⟨i, Finset.mem_univ i, hn⟩

end
end ConformalQFT.Lattice
