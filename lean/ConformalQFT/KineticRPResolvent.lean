import ConformalQFT.KineticRPTime
import ConformalQFT.KineticRPZone

/-! Reflection positivity of each massive resolvent in the Brillouin zone. -/

namespace ConformalQFT.Lattice.TimeResolvent
open Set MeasureTheory ConformalPhi4
open scoped Real
noncomputable section

variable {ι : Type} [Fintype ι]

/-- A positive quadratic form may be integrated entry by entry. -/
lemma integrate {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (F : ι → ι → Ω → ℝ) (a : ι → ℝ) (hi : ∀ i j, Integrable (F i j) μ)
    (h : ∀ᵐ p ∂μ, 0 ≤ ∑ i, ∑ j, a i * a j * F i j p) :
    0 ≤ ∑ i, ∑ j, a i * a j * ∫ p, F i j p ∂μ := by
  have hi' (i j) : Integrable (fun p => a i * a j * F i j p) μ :=
    (hi i j).const_mul _
  have hsum (i) : Integrable (fun p => ∑ j, a i * a j * F i j p) μ :=
    integrable_finsetSum _ fun j _ => hi' i j
  have hp := integral_nonneg_of_ae h
  rw [integral_finsetSum _ fun i _ => hsum i] at hp
  simpa only [integral_finsetSum _ fun j _ => hi' _ j, integral_const_mul] using hp

def resolvent (r : ℝ) (z : Site) (p : R3) := (r + symbol p)⁻¹ * harmonic z p

lemma resolvent_integrable {r : ℝ} (hr : 0 < r) (z : Site) :
    IntegrableOn (resolvent r z) zone := by
  have hc : Continuous (fun p => (r + symbol p)⁻¹) :=
    (continuous_const.add symbol_continuous).inv₀ fun p =>
      (add_pos_of_pos_of_nonneg hr (symbol_bounds p).1).ne'
  exact (hc.mul (harmonic_continuous z)).continuousOn.integrableOn_compact zone_compact

private def mass (r : ℝ) (p : Fin 2 → ℝ) :=
  r + 2 + 2 * ∑ i, (1 - Real.cos (p i))

private lemma mass_gt {r : ℝ} (hr : 0 < r) (p : Fin 2 → ℝ) : 2 < mass r p := by
  have h : 0 ≤ ∑ i, (1 - Real.cos (p i)) :=
    Finset.sum_nonneg fun i _ => sub_nonneg.mpr (Real.cos_le_one _)
  unfold mass
  linarith

private def angle (p : Fin 2 → ℝ) (z : Site) :=
  ∑ i : Fin 2, p i * (z i.succ : ℝ)

private lemma mode_eq (r : ℝ) (x y : Site) (hx : 0 < x 0) (hy : 0 < y 0)
    (t : ℝ) (p : Fin 2 → ℝ) :
    resolvent r (mirror x - y) (point t p) =
      mode (mass r p) (angle p x - angle p y) ((x 0).toNat + (y 0).toNat) t := by
  have ht (z : Site) (hz : 0 < z 0) : ((z 0).toNat : ℝ) = z 0 := by
    exact_mod_cast Int.toNat_of_nonneg hz.le
  have hs : r + symbol (point t p) = mass r p - 2 * Real.cos t := by
    rw [symbol, Fin.sum_univ_succ]
    simp only [point, WithLp.ofLp_toLp, Fin.cons_zero, Fin.cons_succ, mass]
    ring
  rw [resolvent, hs, harmonic, mode, Fin.sum_univ_succ]
  simp only [angle, point, WithLp.ofLp_toLp, Fin.cons_zero, Fin.cons_succ, Pi.sub_apply,
    mirror, if_true, Fin.succ_ne_zero, if_false, Int.cast_sub, Int.cast_neg, Nat.cast_add,
    ht x hx, ht y hy, mul_sub, Finset.sum_sub_distrib]
  congr 2
  ring

private lemma squares (q M : ℝ) (hM : 0 ≤ M) (n : ι → ℕ) (d a : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, a i * a j * (q^(n i + n j) * (M * Real.cos (d i - d j))) := by
  let U := fun i => a i * q^(n i) * Real.cos (d i)
  let V := fun i => a i * q^(n i) * Real.sin (d i)
  have he : ∀ i j, a i * a j * (q^(n i + n j) * (M * Real.cos (d i - d j))) =
      M * (U i * U j + V i * V j) := by
    intro i j
    rw [pow_add, Real.cos_sub]
    unfold U V
    ring
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  exact mul_nonneg hM (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))

/-- At each transverse frequency the dependence on the time separation
is the product of a factor for each of the two sites. -/
lemma positive {r : ℝ} (hr : 0 < r) (x : ι → Site) (hx : ∀ i, 0 < x i 0) (a : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, a i * a j * ∫ p in zone, resolvent r (mirror (x i) - x j) p := by
  let F (i j : ι) (p : Fin 2 → ℝ) :=
    ∫ t in Icc (-π) π, resolvent r (mirror (x i) - x j) (point t p)
  have hs (i j : ι) := slice (resolvent_integrable hr (mirror (x i) - x j))
  simp_rw [fun i j => (hs i j).2]
  refine integrate F a (fun i j => (hs i j).1) (ae_of_all _ fun p => ?_)
  obtain ⟨q, M, hM, h⟩ := coefficients (mass_gt hr p)
  unfold F
  simp_rw [fun i j t => mode_eq r (x i) (x j) (hx i) (hx j) t p, h]
  exact squares q M hM (fun i => (x i 0).toNat) (fun i => angle p (x i)) a

end
end ConformalQFT.Lattice.TimeResolvent
