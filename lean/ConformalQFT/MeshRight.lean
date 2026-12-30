import ConformalQFT.MeshRightRich
import ConformalQFT.MeshStep
import ConformalPhi4.BMS.QuadraticAlgebra

/-! Leading coefficient from the family of single-block factors. The square
on a single block includes the diagonal. Two distinct blocks contribute
both orders of the pair, regardless of connectivity. -/

namespace ConformalQFT.Lattice.Mesh.Step

open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open BMS.Order.Interpolation
open scoped SchwartzMap Real
open private value_shrink from ConformalQFT.MeshShrink

noncomputable section

variable {K F : 𝓢(ℝ,ℝ)} {s : ℝ}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    (he : s ∈ Ioc (3/4:ℝ) (4/5))
    {L σ : ℕ} {hσ : 2 ≤ σ} {Z X : Finset Blk}

def fresh (H L : ℕ) (d : ℝ) (g : ℂ) (C D : Site → ℝ) (φ : BMS.Field σ hσ Z) (X : Finset Blk) :=
  g^2 * (↑(∑ z ∈ pairs H 0 X, Mesh.born C D (fun a => (L:ℝ)^(-d)*readSite (H*L) φ a) z : ℝ):ℂ) /
    (H:ℂ)^6

private def firstTerm (e g : ℂ) (a : Sm → ℝ) (ζ : Sm) := e * (-(g * (a ζ : ℂ)))

private def secondTerm (e g m : ℂ) (a b : Sm → ℝ) (ζ : Sm) :=
  e * ((g * (a ζ : ℂ))^2/2 - m * (b ζ : ℂ))

private lemma rich_cast {P : Measure Sm} {a : Sm → ℝ} (ha : Rich P a) :
    Rich P (fun ζ => (a ζ : ℂ)) :=
  ha.mono (Complex.continuous_ofReal.comp_aestronglyMeasurable ha.meas) (by simp)

private lemma increments {H : ℕ} (hH : Odd H) {x : Blk} (ψ : BMS.Field σ hσ {x})
    (f : Site → ℝ) (hf : ∀ y ∈ region H {x}, readSite H ψ y = f y)
    (g m : ℂ) (c ct : ℝ) (ζ : Sm) :
    meshPotential H ∅ g m c (restrictSmooth σ hσ {x} ζ + ψ) - meshPotential H ∅ g m ct ψ =
      g * (change H c ct .fourth (region H {x}) f ζ : ℂ) +
      m * (change H c ct .square (region H {x}) f ζ : ℂ) := by
  have hp := Quad.singleton_poly 1 x
  rw [meshPotential_eq_region hH hp.2, meshPotential_eq_region hH hp.2,
    Finset.sdiff_empty, ← sub_div, ← Finset.sum_sub_distrib]
  simp only [Mesh.change, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
    Complex.ofReal_sum, ← mul_div_assoc, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun y hy => ?_
  change onsite g m c (readSite H (restrictSmooth σ hσ {x} ζ + ψ) y) -
    onsite g m ct (readSite H ψ y) = _
  rw [read_noise hH hp hy, hf y hy]
  simp only [onsite, Wick.Power.poly, Complex.ofReal_sub]
  ring

private lemma factor_expansion (hc : ∀ z : ℤ, K z = if z = 0 then 1 else 0) (ho : Odd L)
    (k : ℕ) (g m : ℂ) (hg : 0 < g.re) (φ : BMS.Field σ hσ Z) (x : Blk)
    (hx : up (L := L) x ∈ Z) (f : Site → ℝ)
    (hf : ∀ y ∈ region (L^k) {x}, readSite (L^k) (pull ho ((3-2*s)/2) φ hx) y = f y) :
    let d := (3-2*s)/2
    let C := Shell.covariance F s d L k
    let ct := (L:ℝ)^(-(2*d))*Shell.covariance F s d L (k+1) 0
    let P := noise hs hn he (by exact_mod_cast ho.pos : (1:ℝ) ≤ L) k
    let t := fun j => change (L^k) (C 0) ct j (region (L^k) {x}) f
    let e := omitted (L^k) ho d g m ct φ x
    Expansion P (fun z ζ => factorP (L^k) ho d g m (C 0) ct φ z x ζ)
      (firstTerm e g (t .fourth)) (secondTerm e g m (t .fourth) (t .square)) := by
  intro d C ct P t e
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast ho.pos
  let ψ := pull ho d φ hx
  have ht (j) : Rich P (t j) ∧ (∫ ζ, t j ζ ∂P) = 0 :=
    change_mean hs hn he hc hl k _ f j
  have h₁ : Rich P (firstTerm e g (t .fourth)) :=
    (Rich.const e).mul ((Rich.const g).mul (rich_cast (ht .fourth).1)).neg
  have h₂ : Rich P (secondTerm e g m (t .fourth) (t .square)) := by
    unfold secondTerm
    simp only [div_eq_mul_inv]
    exact (Rich.const e).mul (((((Rich.const g).mul (rich_cast (ht .fourth).1)).pow 2).mul
      (Rich.const _)).sub ((Rich.const m).mul (rich_cast (ht .square).1)))
  have h₀ : (∫ ζ, firstTerm e g (t .fourth) ζ ∂P) = 0 := by
    rw [show firstTerm e g (t .fourth) = fun ζ => e * (-(g * (t .fourth ζ : ℂ))) from rfl]
    rw [integral_const_mul, integral_neg, integral_const_mul, integral_complex_ofReal, (ht _).2]
    simp
  have hr : Rich P (fun ζ => localDifference (L^k) g m (C 0) ct (restrictSmooth σ hσ {x} ζ) ψ) :=
    (rich_exp hs hn he ho k g m hg (C 0) ψ).sub (Rich.const _)
  have h := Expansion.cubic h₁ h₂ ((hr.sub h₁).sub h₂) h₀
  have hp (ζ : Sm) := increments (show Odd (L^k) from ho.pow) ψ f hf g 0 (C 0) ct ζ
  have hq (ζ : Sm) := increments (show Odd (L^k) from ho.pow) ψ f hf 0 m (C 0) ct ζ
  simp only [factorP, dif_pos hx, Mesh.single, ← show ψ = pull ho d φ hx from rfl, hp, hq,
    zero_mul, zero_add, add_zero]
  simp only [firstTerm, secondTerm, e, omitted, dif_pos hx, t, ψ] at h ⊢
  exact h

theorem single_expansion (hc : ∀ z : ℤ, K z = if z = 0 then 1 else 0) (ho : Odd L) (k : ℕ)
    (g m : ℂ) (hg : 0 < g.re) (φ : BMS.Field σ hσ Z) (x : Blk) :
    let d := (3-2*s)/2
    let C := Shell.covariance F s d L k
    let ct := (L:ℝ)^(-(2*d))*Shell.covariance F s d L (k+1) 0
    let P := noise hs hn he (by exact_mod_cast ho.pos : (1:ℝ) ≤ L) k
    ∃ a b, Expansion P (fun z ζ => factorP (L^k) ho d g m (C 0) ct φ z x ζ) a b := by
  intro d C ct P
  by_cases hx : up (L := L) x ∈ Z
  · exact ⟨_, _, factor_expansion hs hn he hc ho k g m hg φ x hx
      (readSite (L^k) (pull ho d φ hx)) (fun _ _ => rfl)⟩
  · simp only [factorP, dif_neg hx]
    exact ⟨0, 0, Expansion.zero⟩

private lemma block_eq {H : ℕ} (hH : Odd H) {x : Blk} (hx : x.lev = 0) (z : Site) :
    siteBlock H 0 z = x ↔ z ∈ region H {x} := by
  rw [← Finset.mem_singleton, siteBlock_mem hH (i := 0) (by simp [hx])]

private lemma two_boxes {H : ℕ} (hH : Odd H) {x y : Blk} (hx : x.lev = 0) (hy : y.lev = 0) :
    pairs H 0 {x,y} = (region H {x} ×ˢ region H {y}) ∪ (region H {y} ×ˢ region H {x}) := by
  ext z
  rw [pairs_mem hH, pairSupport, ← Finset.coe_inj, Finset.coe_pair, Finset.coe_pair,
    Set.pair_eq_pair_iff]
  simp only [Finset.mem_union, Finset.mem_product, block_eq hH hx, block_eq hH hy]

private lemma one_box {H : ℕ} (hH : Odd H) {x : Blk} (hx : x.lev = 0) :
    pairs H 0 {x} = region H {x} ×ˢ region H {x} := by
  simpa only [Finset.pair_eq_singleton, Finset.union_idempotent] using two_boxes hH hx hx

private lemma boxes_disjoint {H : ℕ} (hH : Odd H) {x y : Blk} (hx : x.lev = 0) (hy : y.lev = 0)
    (hne : x ≠ y) :
    Disjoint (region H {x} ×ˢ region H {y}) (region H {y} ×ˢ region H {x}) := by
  refine Finset.disjoint_product.mpr (Or.inl (Finset.disjoint_left.mpr fun z h k => ?_))
  exact hne (((block_eq hH hx z).mpr h).symm.trans ((block_eq hH hy z).mpr k))

private lemma second_average {P : Measure Sm} {a b : Sm → ℝ} (ha : Rich P a)
    (hb : Rich P b) (h₀ : (∫ ζ, b ζ ∂P) = 0) (e g m : ℂ) :
    (∫ ζ, secondTerm e g m a b ζ ∂P) = e * (g^2 * (↑(∫ ζ, a ζ * a ζ / 2 ∂P) : ℂ)) := by
  have hj := (((rich_cast ha).mul (rich_cast ha)).int.const_mul (g^2)).div_const (2:ℂ)
  have hk := (rich_cast hb).int.const_mul m
  simp only [secondTerm, mul_pow, pow_two (↑(a _) : ℂ), integral_const_mul]
  erw [integral_sub hj hk, integral_const_mul, integral_complex_ofReal, h₀]
  rw [Complex.ofReal_zero, mul_zero, sub_zero, ← integral_complex_ofReal,
    ← integral_const_mul (g^2)]
  exact congrArg (e * ·) (integral_congr_ae (ae_of_all _ fun ζ => by push_cast; ring))

private lemma first_average {P : Measure Sm} {a b : Sm → ℝ} (ha : Rich P a)
    (hb : Rich P b) (e u g : ℂ) :
    (∫ ζ, firstTerm e g a ζ * firstTerm u g b ζ ∂P) =
      e*u * (g^2 * (↑((∫ ζ, a ζ * b ζ / 2 ∂P) + (∫ ζ, b ζ * a ζ / 2 ∂P)) : ℂ)) := by
  have hi := (ha.mul hb).int.div_const 2
  have hj := (hb.mul ha).int.div_const 2
  rw [← integral_add hi hj, ← integral_complex_ofReal, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  unfold firstTerm
  push_cast
  ring

private lemma pulled_value {H : ℕ} (ho : Odd L) (hH : Odd H) (hz : IsPoly L 1 Z)
    {x : Blk} (hx : up (L := L) x ∈ Z) (d : ℝ) (φ : BMS.Field σ hσ Z) :
    ∀ y ∈ region H {x}, readSite H (pull ho d φ hx) y = (L:ℝ)^(-d)*readSite (H*L) φ y := by
  have h₀ : x.lev = 0 := Nat.succ.inj (hz.2 _ hx)
  have hu : ∀ b ∈ ({x} : Finset Blk), up (L := L) b ∈ Z := by simpa using hx
  intro y hy
  exact value_shrink ho hH (i := 0) (by simp [h₀]) hz.2 hu d φ hy

theorem right_lead (hc : ∀ z : ℤ, K z = if z = 0 then 1 else 0) (ho : Odd L) (k : ℕ)
    (g m : ℂ) (hg : 0 < g.re) (φ : BMS.Field σ hσ Z) (hz : IsPoly L 1 Z)
    (hx : X.image (up (L := L)) = Z) :
    let d := (3-2*s)/2
    let C := Shell.covariance F s d L k
    let D := fun z => (L:ℝ)^(-(2*d))*Shell.covariance F s d L (k+1) z
    let P := noise hs hn he (by exact_mod_cast ho.pos : (1:ℝ) ≤ L) k
    Lead (fun z => ∫ ζ, ∏ x ∈ X, factorP (L^k) ho d g m (C 0) (D 0) φ z x ζ ∂P)
      (Extraction.wt (omitted (L^k) ho d g m (D 0) φ) X * fresh (L^k) L d g C D φ X) := by
  intro d C D P
  let H := L^k
  have hH : Odd H := ho.pow
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast ho.pos
  let f (y : Site) := (L:ℝ)^(-d)*readSite (H*L) φ y
  let e := omitted H ho d g m (D 0) φ
  let t (x : Blk) (j : Wick.Power) := change H (C 0) (D 0) j (region H {x}) f
  let T (x : Blk) (z : ℂ) (ζ : Sm) := factorP H ho d g m (C 0) (D 0) φ z x ζ
  have hu : ∀ x ∈ X, up (L := L) x ∈ Z := fun x h => hx ▸ Finset.mem_image_of_mem _ h
  have hlev (x : Blk) (h : x ∈ X) : x.lev = 0 := Nat.succ.inj (hz.2 _ (hu x h))
  have hex (x : Blk) (h : x ∈ X) :
      Expansion P (T x) (firstTerm (e x) g (t x .fourth))
        (secondTerm (e x) g m (t x .fourth) (t x .square)) :=
    factor_expansion hs hn he hc ho k g m hg φ x (hu x h) f
      (pulled_value ho hH hz (hu x h) d φ)
  have hm (x : Blk) (j : Wick.Power) : Rich P (t x j) ∧ (∫ ζ, t x j ζ ∂P) = 0 :=
    change_mean hs hn he hc hl k _ f j
  have hp (x y : Blk) :
      (∫ ζ, t x .fourth ζ * t y .fourth ζ / 2 ∂P) =
        (∑ z ∈ region H {x} ×ˢ region H {y}, Mesh.born C D f z) / (H:ℝ)^6 :=
    change_product hs hn he hc hl k _ _ f
  change Lead (fun z => ∫ ζ, ∏ x ∈ X, T x z ζ ∂P) (Extraction.wt e X * fresh H L d g C D φ X)
  have hne := Finset.card_pos.mpr (Finset.image_nonempty.mp (hx.symm ▸ hz.1.1))
  by_cases h₁ : X.card = 1
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h₁
    have h := (hex x (by simp)).average
    rw [second_average (hm x .fourth).1 (hm x .square).1 (hm x .square).2, hp] at h
    rw [Extraction.wt, Finset.prod_singleton, fresh, one_box hH (hlev x (by simp))]
    simp only [Finset.prod_singleton, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_natCast, mul_div_assoc] at h ⊢
    exact h
  by_cases h₂ : X.card = 2
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h₂
    have hx₀ := hlev x (by simp)
    have hy₀ := hlev y (by simp)
    have h := (hex x (by simp)).pair (hex y (by simp))
    rw [first_average (hm x .fourth).1 (hm y .fourth).1, hp, hp, ← add_div] at h
    rw [Extraction.wt, Finset.prod_pair hxy, fresh, two_boxes hH hx₀ hy₀,
      Finset.sum_union (boxes_disjoint hH hx₀ hy₀ hxy)]
    simp only [Finset.prod_pair hxy, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_natCast, mul_div_assoc] at h ⊢
    exact h
  have h₃ : 3 ≤ X.card := by omega
  have hzero : pairs H 0 X = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun _ h => (not_le.mpr h₃) (pairs_small h)
  rw [fresh, hzero, Finset.sum_empty, Complex.ofReal_zero, mul_zero, zero_div, mul_zero]
  exact Expansion.many X h₃ hex

end
end ConformalQFT.Lattice.Mesh.Step
