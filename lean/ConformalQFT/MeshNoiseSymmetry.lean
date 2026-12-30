import ConformalQFT.MeshFluctuation
import ConformalPhi4.BMSGaussianSymmetry

/-! Coordinate reflections of lattice shells, and the induced symmetries of
the interpolated Gaussian law. Integer translations act by lattice shifts
of `L^k` sites at depth `k`. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ProbabilityTheory ConformalPhi4 Flow Flow.FC BMS Tiling
open scoped ContDiff SchwartzMap Real FourierTransform
open DCutoff

def reflectSite (i : Fin 3) (z : Site) : Site := fun j => if j = i then -z j else z j

lemma reflectSite_involutive (i : Fin 3) : Function.Involutive (reflectSite i) := by
  intro z
  funext j
  simp only [reflectSite]
  split <;> simp

lemma reflectSite_sub (i : Fin 3) (z w : Site) :
    reflectSite i (z-w) = reflectSite i z - reflectSite i w := by
  funext j
  simp only [reflectSite, Pi.sub_apply]
  split <;> abel

/-- The reflection preserves the frequency cube and the lattice symbol. -/
lemma kernel_reflect (F : ℝ → ℝ) (s ℓ : ℝ) (i : Fin 3) (z : Site) :
    Shell.kernel F s ℓ (reflectSite i z) = Shell.kernel F s ℓ z := by
  let R := reflectCoordIso i
  have hr (p : R3) (j : Fin 3) : R p j = if j = i then -p j else p j := rfl
  have hz : R ⁻¹' zone = zone := by
    ext p
    simp only [mem_preimage, zone, mem_ofPred_eq, hr, apply_ite abs, abs_neg, ite_self]
  have hm (p : R3) : Shell.multiplier F s ℓ (R p) = Shell.multiplier F s ℓ p := by
    simp only [Shell.multiplier, symbol, hr, apply_ite Real.cos, Real.cos_neg, ite_self]
  have hh (p : R3) : harmonic z (R p) = harmonic (reflectSite i z) p := by
    unfold harmonic
    refine congrArg Real.cos (Finset.sum_congr rfl fun j _ => ?_)
    rw [hr, reflectSite]
    split <;> simp
  unfold Shell.kernel Shell.fourier
  conv_rhs =>
    rw [← R.measurePreserving.setIntegral_preimage_emb R.toHomeomorph.measurableEmbedding _ zone, hz]
  simp only [hm, hh]

theorem block_reflect (F : ℝ → ℝ) (s d L : ℝ) (k : ℕ) (A : Set ℝ) (i : Fin 3) (z : Site) :
    Shell.block F s d L k A (reflectSite i z) = Shell.block F s d L k A z := by
  simp only [Shell.block, kernel_reflect]

private lemma reindex_cov {K : 𝓢(ℝ,ℝ)} {d : ℝ} {c : Site → ℝ}
    (e : Site ≃ Site) (θ : E3 → E3)
    (hcoef : ∀ x z, coeff K d (euclid (θ x)) (e z) = coeff K d (euclid x) z)
    (hc : ∀ z w, c (e z - e w) = c (z-w)) (x y : E3) :
    liftCov K d c (euclid (θ x)) (euclid (θ y)) = liftCov K d c (euclid x) (euclid y) := by
  unfold liftCov
  conv_lhs => rw [← e.tsum_eq]
  refine tsum_congr fun z => ?_
  conv_lhs => rw [← e.tsum_eq]
  exact tsum_congr fun w => by rw [hcoef, hcoef, hc]

lemma coeff_shift (K : 𝓢(ℝ,ℝ)) (L k : ℕ) (a : Site) (x : E3) (z : Site) :
    coeff K (spacing L k) (euclid (x - fun j => (a j : ℝ))) (z - (L^k) • a) =
      coeff K (spacing L k) (euclid x) z := by
  unfold coeff
  refine Finset.prod_congr rfl fun j _ => congrArg K ?_
  change (x j - (a j : ℝ)) / spacing L k - ((z j - (L^k) • (a j) : ℤ) : ℝ) =
    x j / spacing L k - (z j : ℝ)
  rw [nsmul_eq_mul, spacing, div_inv_eq_mul, div_inv_eq_mul]
  push_cast
  ring

lemma coeff_reflect {K : 𝓢(ℝ,ℝ)} (hK : ∀ t, K (-t) = K t) (d : ℝ) (i : Fin 3)
    (x : E3) (z : Site) :
    coeff K d (euclid (reflectE i x)) (reflectSite i z) = coeff K d (euclid x) z := by
  unfold coeff
  refine Finset.prod_congr rfl fun j _ => ?_
  change K (reflectE i x j / d - reflectSite i z j) = K (x j / d - z j)
  rw [reflectE_apply, reflectSite]
  split
  · rw [Int.cast_neg, neg_div, neg_sub_neg, ← neg_sub, hK]
  · rfl

variable {K : 𝓢(ℝ,ℝ)} {F : 𝓢(ℝ,ℝ)} {s : ℝ}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    (he : s ∈ Ioc (3/4:ℝ) (4/5)) {L : ℕ} (hl : 1 ≤ (L:ℝ))

/-- Covariance invariance for a pullback implies equality of the laws on
smooth fields, including when the covariance depends on both positions. -/
private lemma noise_preserving (k : ℕ) (T : Sm → Sm) (θ : E3 → E3)
    (hT : ∀ φ x, (T φ : E3 → ℝ) x = (φ : E3 → ℝ) (θ x))
    (hc : ∀ x y, let C := liftCov K (spacing L k) (Shell.fluctuation F s ((3-2*s)/2) L k)
      C (euclid (θ x)) (euclid (θ y)) = C (euclid x) (euclid y)) :
    MeasurePreserving T (noise hs hn he hl k) (noise hs hn he hl k) := by
  let P := noise hs hn he hl k
  have hm : Measurable T := by
    refine meas_iff.mpr fun x => ?_
    simp_rw [hT]
    exact ev_meas_at _
  have hg := noise_gaussian_values hs hn he hl k
  have hmap : IsGaussianProcess (fun (x : E3) (φ : Sm) => (φ : E3 → ℝ) x) (P.map T) := by
    refine ⟨fun I => ⟨?_⟩⟩
    have hev : Measurable (fun φ : Sm => I.restrict (φ : E3 → ℝ)) :=
      measurable_pi_lambda _ fun x => ev_meas_at x
    have heq : (fun φ : Sm => I.restrict (φ : E3 → ℝ)) ∘ T =
        fun φ : Sm => I.restrict (fun x => (φ : E3 → ℝ) (θ x)) := by
      funext φ x
      exact hT φ x
    rw [Measure.map_map hev hm, heq]
    exact ((hg.comp_right θ).hasGaussianLaw I).isGaussian_map
  have hzero (x : E3) : (∫ φ : Sm, (φ : E3 → ℝ) x ∂P) = 0 := by
    simpa only [pa_zero] using noise_mean hs hn he hl k 0 x
  refine ⟨hm, centeredGaussianSm_ext hmap hg (fun x => ?_) hzero (fun x y => ?_)⟩
  · rw [integral_map hm.aemeasurable (ev_meas_at x).aestronglyMeasurable]
    simp_rw [hT]
    exact hzero _
  · have hxy : Measurable (fun φ : Sm => (φ : E3 → ℝ) x * (φ : E3 → ℝ) y) :=
      (ev_meas_at x).mul (ev_meas_at y)
    rw [integral_map hm.aemeasurable hxy.aestronglyMeasurable]
    simp_rw [hT]
    exact (noise_values hs hn he hl k (θ x) (θ y)).trans
      ((hc x y).trans (noise_values hs hn he hl k x y).symm)

theorem noise_shift (k : ℕ) (a : Site) :
    MeasurePreserving (shiftSmooth (fun i => (a i : ℝ))) (noise hs hn he hl k) (noise hs hn he hl k) := by
  refine noise_preserving hs hn he hl k _ (fun x => x - fun i => (a i : ℝ))
    (fun _ _ => rfl) ?_
  refine reindex_cov (Equiv.subRight ((L^k) • a)) _ (coeff_shift K L k a) ?_
  intro z w
  rw [Equiv.subRight_apply, Equiv.subRight_apply, sub_sub_sub_cancel_right]

theorem noise_reflect (hK : ∀ t, K (-t) = K t) (k : ℕ) (i : Fin 3) :
    MeasurePreserving (reflectSmooth i) (noise hs hn he hl k) (noise hs hn he hl k) := by
  let R : Site ≃ Site := ⟨reflectSite i, reflectSite i,
    reflectSite_involutive i, reflectSite_involutive i⟩
  refine noise_preserving hs hn he hl k _ (reflectE i) (fun _ _ => rfl) ?_
  refine reindex_cov R _ (coeff_reflect hK _ i) ?_
  intro z w
  rw [show R z = reflectSite i z from rfl, show R w = reflectSite i w from rfl,
    ← reflectSite_sub, Shell.fluctuation, block_reflect]

end ConformalQFT.Lattice.Mesh
