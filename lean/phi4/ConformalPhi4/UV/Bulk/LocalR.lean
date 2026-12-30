import ConformalPhi4.UV.Bulk.Polynomial

/-! 局部 R 抽取。细块积分中的值和偏导用同一粗块上的 C² 方向半径。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Bulk
open BMS Tiling Classical Extraction Polymer Coupling
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
set_option Elab.async false

namespace RBlock
open private BMS.tr0 BMS.tr1 from ConformalPhi4.WardActivityExtraction
variable {l x : Blk} {L : ℕ} {h d t b : ℝ} {a a' : Fin 6 → ℂ}
local notation "U" => Space (singleton l)

def body (L : ℕ) (d : ℝ) (a : Fin 6 → ℂ) (y : E3) (φ : U) :=
  extractionPolynomial a ((L:ℝ)^(-d) * blockValue φ ((L:ℝ)⁻¹ • y))
    (fun ν => (L:ℝ)^(-d-1) * blockPartial φ ν ((L:ℝ)⁻¹ • y))

lemma regular (B : TraceBound 6 (by decide) {l}) (hL : Odd L) (hx : up (L := L) x = l)
    (d : ℝ) (a : Fin 6 → ℂ) : Regular (fun φ : U => ∫ y in cb x, body L d a y φ) := by
  have hu (y : E3) (hy : y ∈ cb x) : (L:ℝ)⁻¹ • y ∈ cube l.pos := by
    rw [← hx]
    exact cb_sub_cube (shrink_cb hL x ⟨y,hy,rfl⟩)
  let f := fun w : TraceSpace {l} => ∫ y in cb x, extractionPolynomial a
    ((L:ℝ)^(-d) * BMS.tr0 w ((L:ℝ)⁻¹ • y)) (fun ν => (L:ℝ)^(-d-1) * BMS.tr1 w ν ((L:ℝ)⁻¹ • y))
  have he : (fun φ : BMS.Field 6 (show 2 ≤ 6 by decide) {l} => ∫ y in cb x, extractionPolynomial a
      ((L:ℝ)^(-d) * blockValue φ ((L:ℝ)⁻¹ • y))
      (fun ν => (L:ℝ)^(-d-1) * blockPartial φ ν ((L:ℝ)⁻¹ • y))) =
      fun φ => f (traces 6 (show 2 ≤ 6 by decide) _ φ) := by
    funext φ
    refine setIntegral_congr_fun (cb_meas x) fun y hy => ?_
    simp only [BMS.tr0,BMS.tr1,blockValue,blockPartial,read_traces φ ⟨l,mem_singleton_self l⟩ _ (hu y hy)]
  unfold body
  rw [he]
  apply B.of_traces
  have ht (b : {b // b ∈ mi 2}) := trace_smooth (X := {l}) (l := x)
    ⟨l,mem_singleton_self _⟩ b _ (continuous_const_smul _) hu
  have hv := (SmoothBounded.const (((L:ℝ)^(-d):ℝ):ℂ)).mul (ht (zeroIndex 2))
  have hp (ν : Fin 3) := (SmoothBounded.const (((L:ℝ)^(-d-1):ℝ):ℂ)).mul
    (ht ⟨Pi.single ν 1, mem_mi.2 (by fin_cases ν <;> simp)⟩)
  have hs := SmoothBounded.sum (univ : Finset (Fin 3)) (fun ν _ =>
    ((SmoothBounded.const (a (ν.castAdd 3+2))).mul hv).mul (hp ν))
  have hf := ((((SmoothBounded.const (a 0)).mul (hv.pow 4)).add
    ((SmoothBounded.const (a 1)).mul (hv.pow 2))).add hs).add (SmoothBounded.const (a 5))
  simp only [f,extractionPolynomial, Complex.ofReal_mul]
  exact hf.integral

lemma inside (ho : Odd L) (hx : up (L := L) x = l) {y} (hy : y ∈ cb x) :
    (L:ℝ)⁻¹ • y ∈ cube l.pos := by
  rw [← hx]; exact cb_sub_cube (shrink_cb ho x ⟨y,hy,rfl⟩)

lemma meas (ho : Odd L) (hx : up (L := L) x = l) (d : ℝ) (a : Fin 6 → ℂ) (φ : U) :
    AEStronglyMeasurable (fun y => body L d a y φ) (volume.restrict (cb x)) := by
  have hc (i : Spatial.Low) : ContinuousOn (fun y => fieldTrace φ ⟨l,mem_singleton_self l⟩ i
      ((L:ℝ)⁻¹ • y)) (cb x) :=
    ((fieldHasTraces φ).1 _ _).1.comp (continuous_const_smul _).continuousOn
      (fun _ hy => inside ho hx hy)
  have hv : ContinuousOn (fun y => blockValue φ ((L:ℝ)⁻¹ • y)) (cb x) := hc _
  have hp (i) : ContinuousOn (fun y => blockPartial φ i ((L:ℝ)⁻¹ • y)) (cb x) :=
    hc (Spatial.first i)
  apply ContinuousOn.aestronglyMeasurable _ (cb_meas _)
  unfold body extractionPolynomial
  fun_prop

def cost (h b : ℝ) :=
  2*(b*(2*(2*(1*h)))^4) + 2*(b*(2*(2*(1*h)))^2) +
    3*(2*(2*(b*(2*(1*h)))*(2*(1*h)))) + b

lemma cost_nn (hh : 0 ≤ h) (hb : 0 ≤ b) : 0 ≤ cost h b := by unfold cost; positivity

lemma scaled (B : TraceBound 6 (by decide) {l}) (hh : 1 ≤ h) (ht : 0 ≤ t)
    {y} (hy : y ∈ cube l.pos) (i : Spatial.Low) (φ : U) {s : ℝ} (hs : |s| ≤ 1) :
    Deg h t φ 1 (2*(1*h))
      (fun ψ => ((s*fieldTrace ψ ⟨l,mem_singleton_self l⟩ i y : ℝ):ℂ))
      (fun ψ => ((s*fieldTrace ψ ⟨l,mem_singleton_self l⟩ i y : ℝ):ℂ)) := by
  simp only [Complex.ofReal_mul]
  exact ((Deg.scalar (zero_lt_one.trans_le hh) ht φ (s:ℂ)).mono
    (by rw [Complex.norm_real,Real.norm_eq_abs]; exact hs)).mul
    (Deg.read B hh ht φ ⟨l,mem_singleton_self l⟩ hy i)

lemma point (B : TraceBound 6 (by decide) {l}) (ho : Odd L)
    (hh : 1 ≤ h) (ht : 0 ≤ t) (hd : 0 ≤ d) (hb : 1 ≤ b)
    {y} (hy : (L:ℝ)⁻¹ • y ∈ cube l.pos)
    (ha : ∀ i, ‖a i‖ ≤ b ∧ ‖a' i‖ ≤ b ∧ ‖a i-a' i‖ ≤ t) (φ : U) :
    Deg h t φ 4 (cost h b) (body L d a y) (body L d a' y) := by
  have hp := zero_lt_one.trans_le hh
  have hc (i) := Deg.param hp ht φ (ha i).1 (ha i).2.1 ((ha i).2.2.trans (le_mul_of_one_le_left ht hb))
  have hs (r : ℝ) (hr : r ≤ 0) : |(L:ℝ)^r| ≤ 1 := by
    rw [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast ho.pos) hr
  have hv := scaled B hh ht hy (zeroIndex 2) φ (hs _ (neg_nonpos.mpr hd))
  have hw (i) := scaled B hh ht hy (Spatial.first i) φ (hs (-d-1) (by linarith))
  have hn := zero_le_one.trans hb
  have hh' := zero_le_one.trans hh
  let u := fun ψ : U => (((L:ℝ)^(-d)*blockValue ψ ((L:ℝ)⁻¹ • y):ℝ):ℂ)
  let v := fun i (ψ : U) => (((L:ℝ)^(-d-1)*blockPartial ψ i ((L:ℝ)⁻¹ • y):ℝ):ℂ)
  have hm := Deg.sum (φ := φ) (n := 2) hp ht
    (by positivity : 0 ≤ 2*(2*(b*(2*(1*h)))*(2*(1*h)))) (univ : Finset (Fin 3))
    (show (univ : Finset (Fin 3)).card ≤ 3 by simp)
    (F := fun i ψ => a (i.castAdd 3+2)*u ψ*v i ψ)
    (G := fun i ψ => a' (i.castAdd 3+2)*u ψ*v i ψ)
    (fun i _ => ((hc _).mul hv).mul (hw i))
  unfold body extractionPolynomial
  push_cast
  simp only [Complex.ofReal_mul] at hv hw
  simp only [u,v,Complex.ofReal_mul,Nat.cast_ofNat] at hm
  exact ((((hc 0).mul (hv.pow 4)).add ((hc 1).mul (hv.pow 2))).add hm).add (hc 5)

end RBlock
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
    {D : DCutoff} {O : Orbit P ε} {J : O.S.rg.Shell} {X : Finset Blk} {k n : ℕ}

variable {l : Blk} {b d : ℝ}
local notation "U" => Space (singleton l)

def rCost (O : Orbit P ε) (b : ℝ) :=
  (↑(2^(fineSize P.L 8) : ℕ):ℝ) * (8 * (10 * RBlock.cost O.S.rg.h b))

lemma rCost_nn (O : Orbit P ε) (hb : 0 ≤ b) : 0 ≤ rCost O b :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num)
    (mul_nonneg (by norm_num) (RBlock.cost_nn O.hpos.le hb)))

theorem localR (hd : 0 ≤ d) (hb : 1 ≤ b) (hc : CoefPairs O J k d b)
    {W : Finset Blk} (hw : W.card ≤ 8) (φ : U) :
    Deg O.S.rg.h d φ 4 (rCost O b)
      (localExtractR P.L (scalingDimension ε) W (coef O (O.J k) k))
      (localExtractR P.L (scalingDimension ε) W (coef O J k)) := by
  let G := fun I X x (ψ : U) => ∫ y in cb x,
    RBlock.body P.L (scalingDimension ε) (coef O I k X) y ψ
  let A := fun I (X : Finset Blk) (ψ : U) => ∑ x ∈ X.filter (fun x => up (L := P.L) x = l), G I X x ψ
  have hm : (FSp.clos P.L W).card ≤ 2^(fineSize P.L 8) := by
    refine (card_filter_le _ _).trans ?_
    rw [card_powerset]; exact Nat.pow_le_pow_right (by decide) (kids_count hw)
  have hp := RBlock.cost_nn O.hpos.le (zero_le_one.trans hb)
  refine Deg.sum (F := A (O.J k)) (G := A J) O.hpos hd
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (mul_nonneg (by norm_num) hp)) _ hm ?_
  intro X hx
  have hu := (mem_filter.mp hx).2
  refine Deg.sum (F := G (O.J k) X) (G := G J X) O.hpos hd (mul_nonneg (by norm_num) hp)
    _ ((card_filter_le _ _).trans hu.2.1) ?_
  intro x hm
  have hxl := (mem_filter.mp hm).2
  have B := O.trace_one l
  exact Deg.integral O.hpos hd hp (RBlock.meas P.odd hxl _ _) (RBlock.meas P.odd hxl _ _)
    (RBlock.regular B P.odd hxl _ _) (RBlock.regular B P.odd hxl _ _)
    (fun _ hy => RBlock.point B P.odd ((by norm_num : (1:ℝ) ≤ 30).trans O.S.width)
      hd (by unfold scalingDimension; linarith [O.S.sm.range.2]) hb
      (RBlock.inside P.odd hxl hy) (hc X hu.1 hu.2.1)) φ

end
end ConformalPhi4.Flow.FC.UV.Bulk
