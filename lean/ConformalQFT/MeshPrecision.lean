import ConformalQFT.MeshPeriod
import ConformalQFT.MeshMatrix
import ConformalQFT.Kinetic
import Mathlib.Analysis.Normed.Group.Tannery

/-! Absolute Fourier inversion and signed periodization of the kinetic kernel.
Keeping a spatial translation in the walk identity gives the convolution
needed for periodization directly. -/

namespace ConformalQFT.Lattice.Mesh

open MeasureTheory Set ConformalPhi4 Filter Topology

open private walkMode_succ from ConformalQFT.KineticWalk
open private weighted_walk_sum from ConformalQFT.Kinetic
open private site_mul from ConformalQFT.MeshBlocks

private lemma walk_translation (n : ℕ) (z : Site) (p : R3) :
    HasSum (fun y => walk n y * harmonic (z-y) p) (walkMode n z p) := by
  induction n generalizing z with
  | zero =>
    rw [walkMode, pow_zero, one_mul]
    refine (hasSum_ite_eq (0 : Site) (harmonic z p)).congr_fun fun y => ?_
    by_cases hy : y = 0 <;> simp [hy]
  | succ n ih =>
    have hi (i : Fin 3) : HasSum
        (fun y => (walk n (y+axis i) + walk n (y-axis i)) * harmonic (z-y) p)
        (walkMode n (z+axis i) p + walkMode n (z-axis i) p) := by
      refine (((Equiv.addRight (axis i)).hasSum_iff.mpr (ih (z+axis i))).add
        ((Equiv.subRight (axis i)).hasSum_iff.mpr (ih (z-axis i)))).congr_fun fun y => ?_
      change _ = walk n (y+axis i) * harmonic (z+axis i-(y+axis i)) p +
        walk n (y-axis i) * harmonic (z-axis i-(y-axis i)) p
      rw [show z+axis i-(y+axis i) = z-y by abel, show z-axis i-(y-axis i) = z-y by abel,
        add_mul]
    rw [walkMode_succ]
    refine (((ih z).mul_left (1/2)).add
      ((hasSum_sum (s := Finset.univ) (fun i _ => hi i)).mul_left (1/12))).congr_fun fun y => ?_
    rw [walk_succ, add_mul, mul_assoc, mul_assoc, Finset.sum_mul]

/-- The unmodulated, nonnegative mixture has finite mass. It dominates
the double series for every translation and every momentum. -/
private lemma kinetic_translation {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (z : Site) (p : R3) :
    HasSum (fun y => kinetic s y * harmonic (z-y) p) ((symbol p)^s * harmonic z p) := by
  obtain ⟨a, ha, hm, hexp⟩ := exists_walk_weights hs
  let f (u : ℕ × Site) := a u.1 * walk (u.1+1) u.2
  have hpos (u : ℕ × Site) : 0 ≤ f u := mul_nonneg (ha u.1).le (walk_nonneg _ _)
  have hf : Summable f := by
    have hr (n : ℕ) : HasSum (fun y => f (n,y)) (a n) := by
      simpa only [mul_one] using (walk_sum (n+1)).mul_left (a n)
    refine (summable_prod_of_nonneg hpos).mpr ⟨fun n => (hr n).summable, ?_⟩
    exact hm.summable.congr fun n => (hr n).tsum_eq.symm
  let g (u : ℕ × Site) := f u * harmonic (z-u.2) p
  have hg : Summable g := by
    refine hf.of_norm_bounded fun u => ?_
    rw [show g u = f u * harmonic (z-u.2) p from rfl, norm_mul, Real.norm_of_nonneg (hpos u)]
    exact mul_le_of_le_one_right (hpos u) (Real.abs_cos_le_one _)
  have hrow (n : ℕ) : HasSum (fun y => g (n,y))
      (a n * (1 - symbol p / 12)^(n+1) * harmonic z p) := by
    rw [mul_assoc]
    refine ((walk_translation (n+1) z p).mul_left (a n)).congr_fun fun y => ?_
    exact mul_assoc _ _ _
  have hall : HasSum g ((12^s - (symbol p)^s) * harmonic z p) := by
    rw [← (hg.hasSum.prod_fiberwise hrow).unique
      ((hexp _ (symbol_bounds p)).mul_right (harmonic z p))]
    exact hg.hasSum
  have hcol (y : Site) : HasSum (fun n => g (n,y))
      ((12^s * walk 0 y - kinetic s y) * harmonic (z-y) p) :=
    (weighted_walk_sum hs ha hm hexp y).mul_right _
  have ht := ((Equiv.prodComm Site ℕ).hasSum_iff.mpr hall).prod_fiberwise hcol
  have h := ((walk_translation 0 z p).mul_left ((12:ℝ)^s)).sub ht
  rw [walkMode, pow_zero, one_mul, sub_mul, sub_sub_cancel] at h
  refine h.congr_fun fun y => ?_
  rw [sub_mul, mul_assoc, sub_sub_cancel]

theorem kinetic_expansion {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (p : R3) :
    HasSum (fun z => kinetic s z * harmonic z p) ((symbol p)^s) := by
  have h := kinetic_translation hs 0 p
  rw [harmonic_zero, mul_one] at h
  refine h.congr_fun fun z => ?_
  simp only [zero_sub, harmonic, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib,
    Real.cos_neg]

private lemma image_injective {N : ℕ} (hN : 0 < N) (z : Site) :
    Function.Injective (fun w : Site => z - N • w) :=
  fun _ _ h => nsmul_right_injective hN.ne' (sub_right_inj.mp h)

private lemma sum_images {N : ℕ} (hN : 0 < N) (z : Site) (f : Site → ℝ)
    (hf : ∀ y, ¬ (∀ i, (N:ℤ) ∣ (z-y) i) → f y = 0) :
    (∑' y, f y) = ∑' w : Site, f (z - N • w) := by
  refine ((image_injective hN z).tsum_eq (f := f) ?_).symm
  intro y hy
  have hd : ∀ i, (N:ℤ) ∣ (z-y) i := by
    by_contra h
    exact hy (hf y h)
  choose w hw using hd
  have he : z-y = N • w := by
    funext i
    rw [site_mul, hw]
  exact ⟨w, show z - N • w = y by rw [← he, sub_sub_cancel]⟩

private lemma harmonic_average {N : ℕ} (hN : Odd N) (x : Site) :
    (∑ k ∈ cube (N/2), harmonic x (momentum N k)) / (N:ℝ)^3 =
      if (∀ i, (N:ℤ) ∣ x i) then (-1:ℝ)^(x 1 / (N:ℤ)) else 0 := by
  simp_rw [← Grid.character_re]
  rw [← Complex.re_sum, character_sum hN]
  split
  · have hn : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.pos.ne'
    have he (j : ℤ) : (N:ℂ)^3 * (-1:ℂ)^j = ↑((N:ℝ)^3 * (-1:ℝ)^j) := by
      simp [Complex.ofReal_zpow]
    rw [he, Complex.ofReal_re, mul_div_cancel_left₀ _ (pow_ne_zero 3 hn)]
  · rw [Complex.zero_re, zero_div]

theorem kinetic_twist {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) {N : ℕ} (hN : Odd N) (z : Site) :
    discrete N (fun p => (symbol p)^s) z = period N (kinetic s) z := by
  let f (y : Site) := kinetic s y *
    ((∑ k ∈ cube (N/2), harmonic (z-y) (momentum N k)) / (N:ℝ)^3)
  have h : HasSum f (discrete N (fun p => (symbol p)^s) z) := by
    refine ((hasSum_sum (s := cube (N/2)) (fun k _ =>
      kinetic_translation hs z (momentum N k))).div_const ((N:ℝ)^3)).congr_fun fun y => ?_
    unfold f
    rw [← mul_div_assoc, Finset.mul_sum]
  have hf (y : Site) (hy : ¬ (∀ i, (N:ℤ) ∣ (z-y) i)) : f y = 0 := by
    unfold f
    rw [harmonic_average hN, if_neg hy, mul_zero]
  rw [← h.tsum_eq, sum_images hN.pos z f hf, period]
  refine tsum_congr fun w => ?_
  have hd (i : Fin 3) : (N:ℤ) ∣ (N • w) i := ⟨w i, site_mul N w i⟩
  unfold f
  rw [sub_sub_cancel, harmonic_average hN, if_pos hd, site_mul,
    Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hN.pos.ne'), mul_comm]

theorem kinetic_images {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (z : Site) :
    Tendsto (fun N : ℕ => ∑' w : Site, if w = 0 then (0:ℝ) else |kinetic s (z - N • w)|)
      atTop (𝓝 0) := by
  have hsum : Summable (kinetic s) := by
    simpa [harmonic] using (kinetic_expansion hs 0).summable
  let f (N : ℕ) (y : Site) := if y ≠ z ∧ (∀ i, (N:ℤ) ∣ (z-y) i) then |kinetic s y| else 0
  have hf (N : ℕ) (y : Site) (hd : ¬ ∀ i, (N:ℤ) ∣ (z-y) i) : f N y = 0 :=
    if_neg fun h => hd h.2
  have hl (y : Site) : Tendsto (fun N => f N y) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    by_cases hy : y = z
    · simp [f, hy]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (show z-y ≠ (0:Site) from sub_ne_zero.mpr (Ne.symm hy))
    filter_upwards [eventually_gt_atTop ((z-y) i).natAbs] with N hN
    have hd : ¬ ∀ j, (N:ℤ) ∣ (z-y) j := fun h =>
      hi (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h i) (by omega))
    exact (hf N y hd).symm
  have hb : ∀ᶠ N in atTop, ∀ y, ‖f N y‖ ≤ ‖kinetic s y‖ := by
    refine Eventually.of_forall fun N y => ?_
    unfold f
    split <;> simp
  have ht := tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ => (0:ℝ))
    hsum.norm hl hb
  rw [tsum_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [sum_images hN z (f N) (hf N)]
  refine tsum_congr fun w => ?_
  have hd (i : Fin 3) : (N:ℤ) ∣ (N • w) i := ⟨w i, site_mul N w i⟩
  have he : z - N • w = z ↔ w = 0 := by
    simpa only [smul_zero, sub_zero] using (image_injective hN z).eq_iff (a := w) (b := 0)
  simp only [f, sub_sub_cancel, hd, forall_const, and_true, ne_eq, he, ite_not]

end ConformalQFT.Lattice.Mesh
