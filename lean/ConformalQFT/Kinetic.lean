import ConformalQFT.KineticSeries
import ConformalQFT.KineticWalk
import ConformalQFT.KineticVariance

/-! Ferromagnetic couplings of the fractional lattice Laplacian. -/

namespace ConformalQFT.Lattice

open ConformalPhi4 MeasureTheory Set
open scoped Real

private lemma weighted_walk_sum {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) {a : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (hm : HasSum a (12^s))
    (hexp : ∀ x ∈ Icc (0:ℝ) 12, HasSum (fun n => a n * (1 - x / 12)^(n+1)) (12^s - x^s))
    (z : Site) : HasSum (fun n => a n * walk (n+1) z) (12^s * walk 0 z - kinetic s z) := by
  have h : HasSum (fun n => ∫ p in zone, a n * walkMode (n+1) z p)
      (∫ p in zone, (12^s - (symbol p)^s) * harmonic z p) := by
    refine hasSum_integral_of_dominated_convergence (fun n _ => a n)
      (fun n => (Integrable.const_mul (walkMode_integrable (n+1) z) (a n)).1)
      ?_ (ae_of_all _ fun _ => hm.summable) ?_ ?_
    · intro n
      refine ae_of_all _ fun p => ?_
      rw [norm_mul, Real.norm_of_nonneg (ha n).le, walkMode, norm_mul,
        Real.norm_of_nonneg (pow_nonneg (step_bounds p).1 _)]
      exact mul_le_of_le_one_right (ha n).le (mul_le_one₀
        (pow_le_one₀ (step_bounds p).1 (step_bounds p).2) (norm_nonneg _)
        (Real.abs_cos_le_one _))
    · exact continuous_const.continuousOn.integrableOn_compact zone_compact
    · refine ae_of_all _ fun p => ?_
      refine ((hexp _ (symbol_bounds p)).mul_right (harmonic z p)).congr_fun fun n => ?_
      rw [walkMode, step, mul_assoc]
  have hi : IntegrableOn (harmonic z) zone :=
    (harmonic_continuous z).continuousOn.integrableOn_compact zone_compact
  have hx : IntegrableOn (fun p => (symbol p)^s * harmonic z p) zone :=
    ((symbol_continuous.rpow_const (fun _ => Or.inr hs.1.le)).mul
      (harmonic_continuous z)).continuousOn.integrableOn_compact zone_compact
  simp_rw [sub_mul, integral_sub (Integrable.const_mul hi _) hx, integral_const_mul] at h
  simpa only [walk, walkMode, pow_zero, one_mul, kinetic, harmonic, sub_div, mul_div_assoc]
    using h.div_const ((2 * π)^3)

lemma coupling_even (s : ℝ) (z : Site) : coupling s (-z) = coupling s z := by
  simp only [coupling, neg_eq_zero, kinetic, Pi.neg_apply, Int.cast_neg, mul_neg,
    Finset.sum_neg_distrib, Real.cos_neg]

/-- The positive mixture of walk laws has mass `12^s`. Its mass at the origin
is `12^s - kinetic s 0`, leaving exactly `kinetic s 0` off the diagonal. -/
theorem ferromagnetic {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    (∀ z : Site, z ≠ 0 → 0 < coupling s z) ∧ (∀ z, coupling s (-z) = coupling s z) ∧
    HasSum (coupling s) (kinetic s 0) := by
  obtain ⟨a, ha, hm, hexp⟩ := exists_walk_weights hs
  have hcol := weighted_walk_sum hs ha hm hexp
  refine ⟨?_, coupling_even s, ?_⟩
  · intro z hz
    obtain ⟨n, hn⟩ := walk_reaches z
    have h := (mul_pos (ha n) hn).trans_le ((hcol z).summable.le_tsum n
      (fun k _ => mul_nonneg (ha k).le (walk_nonneg _ _)))
    rw [(hcol z).tsum_eq] at h
    simpa [coupling, hz] using h
  · let f (u : ℕ × Site) := a u.1 * walk (u.1+1) u.2
    have hrow (n : ℕ) : HasSum (fun z => f (n,z)) (a n) := by
      simpa only [mul_one] using (walk_sum (n+1)).mul_left (a n)
    have hf : Summable f := by
      refine (summable_prod_of_nonneg (f := f) (fun u =>
        mul_nonneg (ha u.1).le (walk_nonneg _ _))).mpr ⟨fun n => (hrow n).summable, ?_⟩
      exact hm.summable.congr fun n => (hrow n).tsum_eq.symm
    have hmass : HasSum f (12^s) := (hf.hasSum.prod_fiberwise hrow).unique hm ▸ hf.hasSum
    have ht := ((Equiv.prodComm Site ℕ).hasSum_iff.mpr hmass).prod_fiberwise hcol
    have hsub := ht.sub (hasSum_ite_eq (0 : Site) (12^s - kinetic s 0))
    rw [sub_sub_cancel] at hsub
    refine hsub.congr_fun fun z => ?_
    by_cases hz : z = 0 <;> simp [coupling, hz]

end ConformalQFT.Lattice
