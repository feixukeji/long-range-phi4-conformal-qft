import ConformalQFT.MeshWick
import ConformalPhi4.BMS.QuadraticPair

/-! Centered mesh Wick increments and their quartic product. The product
is summed over ordered pairs, retaining coincident sites. -/

namespace ConformalQFT.Lattice.Mesh

open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open BMS.Order.Interpolation BMS.Order.Interpolation.Moment
open scoped SchwartzMap Real

noncomputable def change (H : ℕ) (c d : ℝ) (j : Wick.Power) (E : Finset Site)
    (f : Site → ℝ) (ζ : Sm) : ℝ :=
  (∑ z ∈ E, (j.poly c (sampleNoise H z ζ + f z) - j.poly d (f z))) / (H:ℝ)^3

noncomputable def born (C D : Site → ℝ) (f : Site → ℝ) (z : Site × Site) : ℝ :=
  let u := f z.1
  let v := f z.2
  let r := C (z.1-z.2)
  let t := D (z.1-z.2)
  created u v (D 0) r t + (localPart u (D 0) r t + localPart v (D 0) r t)/2

private lemma rich_sum {P : Measure Sm} [IsFiniteMeasure P] (E : Finset Site)
    (a : Site → Sm → ℝ) (h : ∀ z, Rich P (a z)) :
    Rich P (fun ζ => ∑ z ∈ E, a z ζ) := by
  induction E using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Rich.const _
  | @insert z E hz ih =>
    simp only [Finset.sum_insert hz]
    exact (h z).add ih

private lemma rich_poly {P : Measure Sm} [IsFiniteMeasure P] {a : Sm → ℝ}
    (h : Rich P a) (j : Wick.Power) (c : ℝ) : Rich P (fun ζ => j.poly c (a ζ)) := by
  cases j with
  | linear => exact h
  | square => exact (h.pow 2).sub (Rich.const c)
  | fourth =>
    exact ((h.pow 4).sub ((Rich.const (6*c)).mul (h.pow 2))).add (Rich.const (3*c^2))

variable {K : 𝓢(ℝ,ℝ)} {F : 𝓢(ℝ,ℝ)} {s : ℝ}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    (he : s ∈ Ioc (3/4:ℝ) (4/5))

theorem change_mean (hc : ∀ z : ℤ, K z = if z = 0 then 1 else 0) {L : ℕ}
    (hl : 1 ≤ (L:ℝ)) (k : ℕ) (E : Finset Site) (f : Site → ℝ) (j : Wick.Power) :
    let d := (3-2*s)/2
    let C := Shell.covariance F s d L k
    let D := fun z => (L:ℝ)^(-(2*d))*Shell.covariance F s d L (k+1) z
    let P := noise hs hn he hl k
    Rich P (change (L^k) (C 0) (D 0) j E f) ∧
      (∫ ζ, change (L^k) (C 0) (D 0) j E f ζ ∂P) = 0 := by
  intro d C D P
  let a (z : Site) (ζ : Sm) := j.poly (C 0) (sampleNoise (L^k) z ζ + f z) - j.poly (D 0) (f z)
  have hr (z : Site) : Rich P (sampleNoise (L^k) z) := by
    have hg : ProbabilityTheory.HasGaussianLaw (sampleNoise (L^k) z) P :=
      (noise_gaussian_values hs hn he hl k).hasGaussianLaw_eval _
    exact ⟨hg.integrable.aestronglyMeasurable, fun n =>
      MemLp.integrable_norm_pow' (hg.memLp (by finiteness))⟩
  have ha (z : Site) : Rich P (a z) :=
    (rich_poly ((hr z).add (Rich.const (f z))) j (C 0)).sub (Rich.const _)
  have hz (z : Site) : (∫ ζ, a z ζ ∂P) = 0 := by
    have h := (noise_pair hs hn he hc hl k z z (f z) (f z)).left
    unfold a
    cases j with
    | linear =>
      simpa only [P, Wick.Power.poly, add_sub_cancel_right, sampleNoise, pa_zero] using
        noise_mean hs hn he hl k 0 (point (L^k) z).ofLp
    | square =>
      exact (h.two.sub (Mean.const P (wick2 (D 0) (f z)))).eq.trans (sub_self _)
    | fourth =>
      exact (h.four.sub (Mean.const P (wick4 (D 0) (f z)))).eq.trans (sub_self _)
  change Rich P (fun ζ => (∑ z ∈ E, a z ζ) / ((L^k:ℕ):ℝ)^3) ∧
    (∫ ζ, (∑ z ∈ E, a z ζ) / ((L^k:ℕ):ℝ)^3 ∂P) = 0
  constructor
  · simp only [div_eq_mul_inv]
    exact (rich_sum E a ha).mul (Rich.const _)
  · rw [integral_div, integral_finsetSum _ fun z _ => (ha z).int, Finset.sum_eq_zero
      (fun z _ => hz z), zero_div]

private lemma product_sum (H : ℕ) (E U : Finset Site) (a : Site → ℝ) :
    (∑ x ∈ E, a x) / (H:ℝ)^3 * ((∑ y ∈ U, a y) / (H:ℝ)^3) / 2 =
      (∑ z ∈ E ×ˢ U, a z.1 * a z.2 / 2) / (H:ℝ)^6 := by
  rw [div_mul_div_comm, ← pow_add, div_right_comm, ← Finset.sum_div, Finset.sum_product,
    Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem change_product (hc : ∀ z : ℤ, K z = if z = 0 then 1 else 0) {L : ℕ}
    (hl : 1 ≤ (L:ℝ)) (k : ℕ) (E U : Finset Site) (f : Site → ℝ) :
    let d := (3-2*s)/2
    let C := Shell.covariance F s d L k
    let D := fun z => (L:ℝ)^(-(2*d))*Shell.covariance F s d L (k+1) z
    let P := noise hs hn he hl k
    let t := change (L^k) (C 0) (D 0) .fourth
    (∫ ζ, t E f ζ * t U f ζ / 2 ∂P) = (∑ z ∈ E ×ˢ U, born C D f z) / ((L^k:ℕ):ℝ)^6 := by
  intro d C D P t
  let a (ζ : Sm) (z : Site) := wick4 (C 0) (sampleNoise (L^k) z ζ + f z) - wick4 (D 0) (f z)
  let b (z : Site × Site) (ζ : Sm) := a ζ z.1 * a ζ z.2 / 2
  have hb (z : Site × Site) : Mean P (b z) (born C D f z) :=
    (noise_pair hs hn he hc hl k z.1 z.2 (f z.1) (f z.2)).centered
  have ht (ζ : Sm) : t E f ζ * t U f ζ / 2 =
      (∑ z ∈ E ×ˢ U, b z ζ) / ((L^k:ℕ):ℝ)^6 :=
    product_sum (L^k) E U (a ζ)
  simp_rw [ht]
  rw [integral_div, integral_finsetSum _ fun z _ => (hb z).int]
  exact congrArg (· / ((L^k:ℕ):ℝ)^6) (Finset.sum_congr rfl fun z _ => (hb z).eq)

end ConformalQFT.Lattice.Mesh
