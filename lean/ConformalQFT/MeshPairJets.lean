import ConformalQFT.MeshPairMass
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Uniform mixed directional derivatives of Q. The two divided
differences use the cut radius at every pair, including coincident
points. This permits the same polynomial bounds on and off the diagonal. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set Filter Topology ConformalPhi4 Flow Flow.FC BMS Tiling
open BMS.QEstimate (Scale Jets Poly cubicPair quadraticPair linearPair)
open scoped ContDiff ENNReal
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
set_option Elab.async false

namespace Q
abbrev Samples (H i : ℕ) (X : Finset Blk) := ↥(pairs H i X)
variable {H L i σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}
    {A : ℝ} {C : Site → ℝ} {w : Kernels}
local notation "V" => BMS.Field σ hσ X
local notation "q" => directionNorm σ hσ X
local notation "S" => Samples H i X
local notation "μS" => (Measure.count : Measure S)

def displacement (p : S) := p.val.1 - p.val.2
def read (f : Site × Site → Site) (φ : V) (p : S) : ℂ := readSite H φ (f p)
def slope (φ : V) (p : S) :=
  (read Prod.fst φ p - read Prod.snd φ p) / (radius H (displacement p) : ℂ)
def ratio (H : ℕ) (C : Site → ℝ) (z : Site) := (C 0 - C z) / (radius H z)^2

def normalized (C : Site → ℝ) (w : Kernels) (φ : V) (p : S) : ℂ :=
  let u := read Prod.fst φ p
  let v := read Prod.snd φ p
  let t := slope φ p
  let z := displacement p
  8 * adjusted H w 0 z * cubicPair u v (C 0) (C z) -
  18 * adjusted H w 1 z * quadraticPair u v t (C 0) (C z) (ratio H C z) -
  24 * adjusted H w 2 z * linearPair t (ratio H C z)

def weight (g : ℂ) (p : S) : ℂ :=
  g^2 * (pairMajorant H (displacement p) : ℂ) / (H:ℂ)^6

lemma ratio_bound (hH : Odd H) (ha : 1 ≤ A) (hc : CovBound H A C) (z : Site) :
    |ratio H C z| ≤ A := by
  have hh := radius_pos hH z
  rw [ratio,abs_div,abs_of_nonneg (sq_nonneg (radius H z)),div_le_iff₀ (by positivity)]
  exact (hc z).2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (point_le_radius _ _) _) (zero_le_one.trans ha))

lemma read_poly (hH : Odd H) (hp : IsPoly L i X) (T : TraceBound σ hσ X)
    {s : Scale V} (hq : s.q = q) (f : Site × Site → Site)
    (hf : ∀ z, z ∈ pairs H i X → f z ∈ region H X) :
    Poly μS s 1 1 (read f) := by
  refine Poly.linear (by rw [hq]; exact T)
    (fun _ => (measurable_of_countable _).aestronglyMeasurable) ?_ ?_ ?_
  · intro φ ψ
    exact ae_of_all _ fun p =>
      QEstimate.read_add Prod.fst φ ψ ((point H (f p)).ofLp,0)
  · intro c φ
    exact ae_of_all _ fun p =>
      QEstimate.read_smul Prod.fst c φ ((point H (f p)).ofLp,0)
  · intro φ
    refine ae_of_all _ fun p => ?_
    obtain ⟨x,hx,hz⟩ := Finset.mem_biUnion.mp (hf p.val p.property)
    rw [read,Complex.norm_real,Real.norm_eq_abs,hq]
    exact (element_le hH hz φ hp hx).trans
      (le_mul_of_one_le_left (apply_nonneg _ _) (one_le_two.trans s.two))

lemma slope_poly (hH : Odd H) (hl : 0 < L) (hp : IsPoly L i X) (T : TraceBound σ hσ X)
    {s : Scale V} (hq : s.q = q) (ha : 6 ≤ s.A) : Poly μS s 1 1 slope := by
  refine Poly.linear (by rw [hq]; exact T)
    (fun _ => (measurable_of_countable _).aestronglyMeasurable) ?_ ?_ ?_
  · intro φ ψ
    refine ae_of_all _ fun p => ?_
    have h (f : Site × Site → Site) : read f (φ+ψ) p = read f φ p + read f ψ p :=
      QEstimate.read_add Prod.fst φ ψ ((point H (f p)).ofLp,0)
    rw [Pi.add_apply,slope,h,h,slope,slope]
    ring
  · intro c φ
    refine ae_of_all _ fun p => ?_
    have h (f : Site × Site → Site) : read f (c • φ) p = c • read f φ p :=
      QEstimate.read_smul Prod.fst c φ ((point H (f p)).ofLp,0)
    rw [Pi.smul_apply,slope,h,h,slope]
    simp only [Complex.real_smul]
    ring
  · intro φ
    refine ae_of_all _ fun p => ?_
    have ht := radius_pos hH (displacement p)
    rw [hq,slope,read,read,← Complex.ofReal_sub,norm_div,Complex.norm_real,
      Complex.norm_real,Real.norm_eq_abs,Real.norm_of_nonneg ht.le,div_le_iff₀ ht]
    exact (slope_bound hH hl hp p.property φ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha (apply_nonneg _ _)) ht.le)

lemma normalized_poly (hH : Odd H) (hl : 0 < L) (hp : IsPoly L i X) (T : TraceBound σ hσ X)
    (ha : 1 ≤ A) (hw : KernelBound H A w) (hc : CovBound H A C)
    {s : Scale V} (hq : s.q = q) (hA : 24*A ≤ s.A) :
    Poly μS s 100 6 (normalized C w) := by
  classical
  have hu := read_poly hH hp T hq Prod.fst fun _ hz =>
    (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
  have hv := read_poly hH hp T hq Prod.snd fun _ hz =>
    (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).2
  have ht := slope_poly hH hl hp T hq (by linarith)
  have h₀ := Poly.scalar (μ := μS) (s := s) (C 0 : ℂ) (by
    rw [Complex.norm_real,Real.norm_eq_abs]; linarith [(hc 0).1])
  have h₁ : Poly μS s 1 0 (fun _ z => (C (displacement z) : ℂ)) := by
    refine Poly.fixed (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (hc _).1.trans (by linarith)
  have h₂ : Poly μS s 1 0 (fun _ z => (ratio H C (displacement z) : ℂ)) := by
    refine Poly.fixed (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (ratio_bound hH ha hc _).trans (by linarith)
  have K (p) : Poly μS s 1 0 (fun _ z => adjusted H w p (displacement z)) :=
    Poly.fixed (measurable_of_countable _).aestronglyMeasurable
      (ae_of_all _ fun z => (adjusted_spec hH (zero_le_one.trans ha) hw p _).1.trans (by linarith))
  have num (a : ℂ) (hb : ‖a‖ ≤ 24) := Poly.scalar (μ := μS) (s := s) a (hb.trans (by linarith))
  have a₂ := num 2 (by norm_num)
  have a₃ := num 3 (by norm_num)
  have a₄ := num 4 (by norm_num)
  have a₆ := num 6 (by norm_num)
  have a₈ := num 8 (by norm_num)
  have a₉ := num 9 (by norm_num)
  have a₁₈ := num 18 (by norm_num)
  have a₂₄ := num 24 (by norm_num)
  have p₀ := (hu.pow 3).mul (hv.pow 3)
  have p₁ := (a₃.mul h₀).mul ((hu.mul (hv.pow 3)).add ((hu.pow 3).mul hv))
  have p₂ := ((a₉.mul (h₀.pow 2)).mul hu).mul hv
  have p₃ := ((a₉.mul h₁).mul (hu.pow 2)).mul (hv.pow 2)
  have p₄ := ((a₉.mul h₀).mul h₁).mul ((hu.pow 2).add (hv.pow 2))
  have p₅ := (a₉.mul (h₀.pow 2)).mul h₁
  have p₆ := ((a₁₈.mul (h₁.pow 2)).mul hu).mul hv
  have P := (((((((p₀.sub p₁).add p₂).sub p₃).add p₄).sub p₅).add p₆).sub (a₆.mul (h₁.pow 3)))
  have b₀ := (ht.pow 2).mul ((hu.add hv).pow 2)
  have b₁ := (a₄.mul h₀).mul (ht.pow 2)
  have b₂ := ((a₈.mul h₂).mul hu).mul hv
  have b₃ := (a₄.mul h₂).mul (h₀.add h₁)
  have Q := ((b₀.sub b₁).sub b₂).add b₃
  have W := (ht.pow 2).sub (a₂.mul h₂)
  exact ((((a₈.mul (K 0)).mul P).sub ((a₁₈.mul (K 1)).mul Q)).sub
    ((a₂₄.mul (K 2)).mul W)).mono (by decide) (by decide)

lemma factorization (hH : Odd H) (ha : 0 ≤ A) (hw : KernelBound H A w)
    (g : ℂ) (C : Site → ℝ) (φ : V) (p : S) :
    weight g p * normalized C w φ p = g^2 * pairValue H w C φ p / (H:ℂ)^6 := by
  let z := displacement p
  let u := readSite H φ p.val.1
  let v := readSite H φ p.val.2
  have h (j) := (adjusted_spec hH ha hw j z).2
  obtain ⟨h₀,h₁,h₂⟩ := QEstimate.cancellations u v (C 0) (C z) (radius_pos hH z)
  simp only [weight,normalized,slope,read,pairValue,wickPair,ratio]
  change g^2 * (pairMajorant H z : ℂ) / (H:ℂ)^6 * _ =
    g^2 * (8*w 0 z*(W33 u v (C 0) (C z) : ℂ) - 18*w 1 z*(W22 u v (C 0) (C z) : ℂ) -
      24*w 2 z*(W11 u v (C 0) (C z) : ℂ)) / (H:ℂ)^6
  rw [h₀,h₁,h₂,div_mul_eq_mul_div,mul_assoc (g^2)]
  have e₀ : w 0 z = (pairMajorant H z:ℂ) * adjusted H w 0 z := by
    simpa [QEstimate.mult] using (h 0).symm
  have e₁ : w 1 z * (radius H z : ℂ)^2 = (pairMajorant H z:ℂ) * adjusted H w 1 z := by
    simpa [QEstimate.mult] using (h 1).symm
  have e₂ : w 2 z * (radius H z : ℂ)^2 = (pairMajorant H z:ℂ) * adjusted H w 2 z := by
    simpa [QEstimate.mult] using (h 2).symm
  rw [e₀,mul_assoc (18:ℂ) (w 1 z),← mul_assoc (w 1 z),e₁,
    mul_assoc (24:ℂ) (w 2 z),← mul_assoc (w 2 z),e₂]
  unfold u v z
  ring

lemma as_integral (hH : Odd H) (hp : IsPoly L i X) (ha : 0 ≤ A) (hw : KernelBound H A w)
    (g : ℂ) (C : Site → ℝ) :
    meshQ (hσ := hσ) (X := X) H L i g C w =
      fun φ => ∫ p, weight g p * normalized C w φ p ∂μS := by
  funext φ
  rw [meshQ,if_pos hp,integral_count,← Finset.sum_coe_sort (pairs H i X),
    Finset.mul_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun p _ => (factorization hH ha hw g C φ p).symm

def mass := majorant_pairs.choose
def price (n : ℕ) (A : ℝ) := mass * (QEstimate.base n A)^100

lemma price_pos (n : ℕ) (ha : 1 ≤ A) : 0 < price n A :=
  mul_pos majorant_pairs.choose_spec.1
    (pow_pos (by unfold QEstimate.base; have := zero_lt_one.trans_le ha; positivity) _)

lemma weight_bound (hH : Odd H) (hp : IsPoly L i X) (hx : X.card ≤ 2) (g : ℂ) :
    (∫ p, ‖weight g p‖ ∂μS) ≤ ‖g‖^2 * mass := by
  rw [integral_count]
  simp only [weight,norm_div,norm_mul,norm_pow,Complex.norm_real,Complex.norm_natCast,
    Real.norm_of_nonneg (majorant_nonneg hH _),displacement,← Finset.sum_div,← Finset.mul_sum]
  rw [Finset.sum_coe_sort (pairs H i X) (fun z => pairMajorant H (z.1-z.2)),mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (majorant_pairs.choose_spec.2 H hH i X hp.2 hx) (sq_nonneg _)

theorem local_jets (n : ℕ) (hH : Odd H) (hl : 0 < L) (hp : IsPoly L i X) (hx : X.card ≤ 2)
    (T : TraceBound σ hσ X) (ha : 1 ≤ A) (hw : KernelBound H A w) (hc : CovBound H A C)
    (φ : V) (g : ℂ) {R h : ℝ} (hr : 1 ≤ R) (hh : h ≤ R) (hφ : q φ ≤ R) :
    Jets q φ h n (price n A * ‖g‖^2 * R^6) (meshQ H L i g C w) := by
  have hb : 24*A ≤ QEstimate.base n A := le_add_of_nonneg_right (by positivity)
  have hb' : 2^n ≤ QEstimate.base n A := le_add_of_nonneg_left (by linarith)
  let s : Scale V := ⟨q,φ,h,n,QEstimate.base n A,R,by linarith,hb',hr,hφ,hh⟩
  have hpoly := normalized_poly hH hl hp T ha hw hc (s := s) rfl hb
  have hi : Integrable (weight g) μS := integrable_count_iff.mpr (hasSum_fintype _).summable
  rw [as_integral hH hp (zero_le_one.trans ha) hw]
  refine (hpoly.integrate hi).mono ?_
  have hR := zero_le_one.trans hr
  exact (mul_le_mul_of_nonneg_right (weight_bound hH hp hx g)
    (by positivity : 0 ≤ (QEstimate.base n A)^100 * R^6)).trans_eq (by unfold price; ring)

theorem activity (n : ℕ) (hH : Odd H) (hl : 0 < L) (i : ℕ) (T : TraceBound σ hσ X)
    (ha : 1 ≤ A) (hw : KernelBound H A w) (hc : CovBound H A C) (g : ℂ) :
    ∃ R : BMS.Order.Activity n σ hσ X, R.toFun = meshQ H L i g C w := by
  classical
  refine QEstimate.activity_of_jets n T _ (fun R hR => ?_)
  by_cases hp : IsPoly L i X
  · by_cases hx : X.card ≤ 2
    · exact ⟨_,fun φ hφ => local_jets (n+1) hH hl hp hx T ha hw hc φ g hR le_rfl hφ⟩
    · rw [meshQ_large (lt_of_not_ge hx)]
      exact ⟨0,fun _ _ => Jets.const _ (by simp)⟩
  · unfold meshQ
    simp only [if_neg hp]
    exact ⟨0,fun _ _ => Jets.const _ (by simp)⟩

end Q
end
end ConformalQFT.Lattice.Mesh
