import ConformalQFT.MeshTwin
import ConformalQFT.MeshProjection
import ConformalPhi4.BMS.Cubic

/-! The cubic coefficient of the difference of the two mesh paths is
the single remainder insertion minus its mesh projection. -/

namespace ConformalQFT.Lattice.Mesh.Contour
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
  BMS.Order.Interpolation BMS.Order.Interpolation.Cubic
open private BMS.Order.Interpolation.Cubic.insertion from ConformalPhi4.BMS.CubicIdentify

section
variable {σ L : ℕ} {hσ : 2 ≤ σ} {Z : Finset Blk}

private lemma probes_withoutR (u : Input σ hσ) (μ : Measure Sm) (b : ℝ) :
    probes u.withoutR μ b = 0 := by
  have he (j : ℕ) : iteratedDeriv j (fun _ : ℝ => (0:ℂ)) 0 = 0 := by
    cases j <;> simp
  funext X i
  simp only [probes, Input.withoutR, extractR, averagedR, integral_zero, he,
    remainderCoefficients, sub_zero, zero_div, zero_mul, mul_zero, add_zero]
  fin_cases i <;> rfl

private lemma cubic_terms (q r r' : ℂ) :
    Cubic.Pair (fun z => z^2*q + z^3*r) (fun z => z^2*q + z^3*r') 0 (r-r') := by
  refine ⟨by fun_prop, by fun_prop, by simp, by simp, fun _ => r-r',
    differentiableAt_const _, rfl, ?_⟩
  exact Filter.Eventually.of_forall fun z => by ring

private noncomputable def projected (M L : ℕ) (d : ℝ) (a : Coefficients)
    (φ : BMS.Field σ hσ Z) (W : Finset Blk) (l : Blk) :=
  if hl : l ∈ Z then
    meshExtractR M L d W a (restrictField (Finset.singleton_subset_iff.mpr hl) φ)
  else 0

private lemma counter_gap (M L : ℕ) (d c : ℝ) (v : ℕ → Site → ℝ) (g : ℂ) (a : Coefficients)
    (φ : BMS.Field σ hσ Z) (W : Finset Blk) (l : Blk) :
    Cubic.Pair (fun z => Mesh.Step.counter M L d c v g a φ z W l)
      (fun z => Mesh.Step.counter M L d c v g 0 φ z W l) 0 (projected M L d a φ W l) := by
  by_cases hl : l ∈ Z
  · let ψ := restrictField (Finset.singleton_subset_iff.mpr hl) φ
    have hzero : meshExtractR M L d W 0 ψ = 0 := by
      simp [meshExtractR, extractionValue, extractionPolynomial]
    simp only [Mesh.Step.counter, projected, dif_pos hl]
    change Cubic.Pair (fun z => z^2 * meshExtractQ (M*L) v g c W ψ + z^3 * meshExtractR M L d W a ψ)
      (fun z => z^2 * meshExtractQ (M*L) v g c W ψ + z^3 * meshExtractR M L d W 0 ψ)
      0 (meshExtractR M L d W a ψ)
    rw [hzero]
    simpa only [sub_zero] using cubic_terms (meshExtractQ (M*L) v g c W ψ) (meshExtractR M L d W a ψ) 0
  · simp only [Mesh.Step.counter, projected, dif_neg hl]
    exact Cubic.Pair.const 0

private lemma vacuum_gap (M L : ℕ) (d c : ℝ) (v : ℕ → Site → ℝ) (g : ℂ) (a : Coefficients)
    (l : Blk) :
    Cubic.Pair (fun z => Mesh.Step.vacuum M L d c v g a z l)
      (fun z => Mesh.Step.vacuum M L d c v g 0 z l) 0
      (∑ W ∈ sm L l, (rVacuum L ((L:ℝ)^(-(2*d))*c) W l a -
        rVacuum L ((L:ℝ)^(-(2*d))*c) W l 0)) := by
  let q W := qVacuum (M*L) v g W l
  let r W := rVacuum L ((L:ℝ)^(-(2*d))*c) W l
  exact Cubic.Pair.sum0 (F := fun W z => z^2*q W + z^3*r W a)
    (G := fun W z => z^2*q W + z^3*r W 0) (sm L l) (fun W _ => cubic_terms (q W) (r W a) (r W 0))

/-- A cover with more than eight blocks has no small fine preimage. -/
private lemma projection_sum (M : ℕ) (d : ℝ) (a : Coefficients) (hz : IsPoly L 1 Z)
    (φ : BMS.Field σ hσ Z) :
    (if Z ∈ SmA L (nb Z) then ∑ l ∈ Z, projected M L d a φ Z l else 0) =
      ∑ l : Z, meshExtractR M L d Z a (restrictField (Finset.singleton_subset_iff.mpr l.property) φ) := by
  split
  · rw [← Finset.sum_coe_sort Z]
    exact Finset.sum_congr rfl fun i _ => dif_pos i.property
  · rename_i h
    have hn : ¬ Z.card ≤ 8 := fun h8 => h (mem_SmA.mpr ⟨self_nb _, hz.1, h8⟩)
    have he : FSp.clos L Z = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun X hx => ?_
      obtain ⟨_,_,h8,heq⟩ := Finset.mem_filter.mp hx
      exact hn (heq ▸ Finset.card_image_le.trans h8)
    simp [meshExtractR, he]

private lemma identify_linear (M : ℕ) (ho : Odd L) (ε b : ℝ) (μ : Measure Sm) (u : Input σ hσ)
    (hz : IsPoly L 1 Z) (hsupp : SupportedOnPolymers L 0 u.R) (φ : BMS.Field σ hσ Z) :
    let w := Mesh.Step.omitted M ho (scalingDimension ε) u.g u.m b φ
    firstSum L (kids L (nb Z)) μ w (inserted ho (scalingDimension ε) u φ) Z -
      Extraction.wt (blockedWeight L (kids L (nb Z)) w) Z *
        (if Z ∈ SmA L (nb Z) then
          ∑ i ∈ Z, projected M L (scalingDimension ε) (probes u μ b) φ Z i else 0) =
      meshLinear M ho ε b μ u Z φ := by
  intro w
  let v : StepInput σ hσ := ⟨u.g,u.m,0,u.R⟩
  change firstSum L (kids L (nb Z)) μ w (Cubic.insertR ho ε v φ) Z - _ = _
  rw [BMS.Order.Interpolation.Cubic.insertion (u := v) ho hz hsupp, Quad.blocked ho hz,
    projection_sum _ _ _ hz]
  simp only [meshLinear, if_pos hz]
  rfl

end

theorem cubic_vanish {n L σ : ℕ} {hσ : 2 ≤ σ} {Z : Finset Blk} {h κ α : ℝ}
    (F : ℝ → ℝ) (ε : ℝ) (ho : Odd L) (k : ℕ) (μ : Measure Sm) (u : Input σ hσ)
    (hk : 0 < κ) (hh : 0 < h) (hz : IsPoly L 1 Z) (φ : BMS.Field σ hσ Z)
    (hsupp : SupportedOnPolymers L 0 u.R)
    (hi : ∀ X : Finset Blk, (∀ x ∈ X, x.lev = 0) → Integrable (regulator σ hσ κ α X) μ)
    (H : Admits n (L^k) L h κ α (cov F ε L k) (ct F ε L k) u)
    (H₀ : Admits n (L^k) L h κ α (cov F ε L k) (ct F ε L k) u.withoutR) :
    BMS.Order.Vanish 3 (fun z => Mesh.Step.path F (power ε) ho k μ u z Z φ -
      Mesh.Step.path F (power ε) ho k μ u.withoutR z Z φ -
      z^3 * meshLinear (L^k) ho ε (ct F ε L k) μ u Z φ) := by
  let M := L^k
  let d := scalingDimension ε
  let C := cov F ε L k
  let b := ct F ε L k
  let c := cov F ε L (k+1) 0
  let v := added F (power ε) L k
  let g := scalePower L d 4 * u.g
  let a := probes u μ b
  let Λ := kids L (nb Z)
  let w := Mesh.Step.omitted M ho d u.g u.m b φ
  let p := Mesh.Step.factorP M ho d u.g u.m (C 0) b φ
  let S (t : Input σ hσ) (z : ℂ) :=
    fluctStep L μ Λ w (Mesh.Step.factorK M ho d C b t φ z) (p z)
  obtain ⟨hK,hP⟩ := Contour.twins (d := d) ho hk hh hz φ H H₀
  have hfl := Cubic.fluct_pair ho hz.2 w hK hP hi
  have hpair := Cubic.extract_pair L (blockedWeight L Λ w)
    (K := S u) (K' := S u.withoutR) (k := firstSum L Λ μ w (inserted ho d u φ)) hfl
    (F := Mesh.Step.counter M L d c v g a φ) (F' := Mesh.Step.counter M L d c v g 0 φ)
    (f := projected M L d a φ) (counter_gap M L d c v g a φ)
    (E := Mesh.Step.vacuum M L d c v g a) (E' := Mesh.Step.vacuum M L d c v g 0)
    (vacuum_gap M L d c v g a) (Extraction.mem_polys.mpr ⟨self_nb Z, hz.1.1⟩)
  have hid := identify_linear M ho ε b μ u hz hsupp φ
  change firstSum L Λ μ w (inserted ho d u φ) Z -
    Extraction.wt (blockedWeight L Λ w) Z *
      (if Z ∈ SmA L (nb Z) then ∑ i ∈ Z, projected M L d a φ Z i else 0) = _ at hid
  rw [hid] at hpair
  simp only [Mesh.Step.path, dimension, if_pos hz, probes_withoutR, finiteStep,
    image_kids ho (i := 0) (nb_lev hz.2)]
  exact hpair.vanish

end ConformalQFT.Lattice.Mesh.Contour
