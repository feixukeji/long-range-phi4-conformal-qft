import ConformalQFT.MeshPotential
import ConformalPhi4.BMSExtractionSymmetry

/-! Symmetry of the extraction probes for a law invariant under integer
translations and coordinate reflections. The probes are continuous fields
even when the interaction is sampled on the mesh. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical

open private BMS.relatedFields_shift BMS.relatedFields_reflect BMS.bar_translate
  BMS.bar_reflect BMS.mixedJet_neg BMS.remainderCoefficients_mixed
  from ConformalPhi4.BMSExtractionSymmetry

noncomputable section

variable {L σ : ℕ} {hσ : 2 ≤ σ} {P : Measure Sm}
    {R : ∀ X : Finset Blk, BMS.Field σ hσ X → ℂ}

local instance (x : Blk) : MeasurableSpace (BlockL2 x) := borel _
local instance (x : Blk) : BorelSpace (BlockL2 x) := ⟨rfl⟩
local instance (x : Blk) : SecondCountableTopology (BlockL2 x) := Lp.SecondCountableTopology

/-- Change variables in the fluctuation average along a probe line.
Measurability follows from continuity on the target polymer. -/
private lemma line_transform {X Y : Finset Blk} {T : Sm → Sm}
    (hmp : MeasurePreserving T P P)
    (hlin : ∀ (ζ φ : Sm) (t : ℝ), T (ζ + t • φ) = T ζ + t • T φ)
    (hinv : ∀ φ : Sm, R Y (restrictSmooth σ hσ Y (T φ)) = R X (restrictSmooth σ hσ X φ))
    (hreg : Continuous (R Y)) {f f' : Sm} (hf : T f = f') :
    (fun t : ℝ => averagedR P (restrictSmooth σ hσ Y) (R Y) (t • restrictSmooth σ hσ Y f')) =
      (fun t : ℝ => averagedR P (restrictSmooth σ hσ X) (R X) (t • restrictSmooth σ hσ X f)) := by
  funext t
  let F := fun ζ : Sm => R Y (restrictSmooth σ hσ Y (ζ + t • f'))
  have hm : Measurable F := hreg.measurable.comp
    ((restrictSmooth_measurable σ hσ Y).comp (measurable_add_const _))
  simp only [averagedR, ← map_smul, ← map_add]
  change (∫ ζ, F ζ ∂P) = _
  nth_rw 1 [← hmp.map_eq]
  rw [integral_map hmp.aemeasurable hm.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  simpa only [F, hlin, hf] using hinv (ζ + t • f)

private lemma probe_translate (hs : RemainderSymmetry L 0 R) (a : Site)
    (ht : MeasurePreserving (shiftSmooth (fun i => (a i : ℝ))) P P)
    {X : Finset Blk} (hX : IsPoly L 0 X) (hreg : Continuous (R (X.image (translateBlock a))))
    (g m : ℂ) (c : ℝ) :
    let Y := X.image (translateBlock a)
    extractR P (restrictSmooth σ hσ Y) (R Y) g m c =
      extractR P (restrictSmooth σ hσ X) (R X) g m c := by
  intro Y
  let T := shiftSmooth (fun i => (a i : ℝ))
  have hline {f f' : Sm} (hf : T f = f') :=
    line_transform (R := R) (X := X) (Y := Y) ht (fun _ _ _ => by ext z; rfl)
      (fun φ => hs.translation X hX a _ _ (BMS.relatedFields_shift a X φ)) hreg hf
  have hone : T (cst 1) = cst 1 := by ext z; rfl
  have hcoord (ν : Fin 3) : T (crdF ν (bar X ν)) = crdF ν (bar Y ν) := by
    ext z
    change z ν - (a ν : ℝ) - bar X ν = z ν - bar (X.image (translateBlock a)) ν
    rw [BMS.bar_translate a hX.1.1]
    ring
  have hboth (ν : Fin 3) : T (cst 1 + crdF ν (bar X ν)) = cst 1 + crdF ν (bar Y ν) := by
    rw [← hone, ← hcoord ν]
    ext z
    rfl
  have hcard : Y.card = X.card := Finset.card_image_of_injective X (blockTranslation a).injective
  simp only [extractR, ← map_add, hcard, hline hone, fun ν => hline (hcoord ν),
    fun ν => hline (hboth ν)]

private lemma probe_reflect (hs : RemainderSymmetry L 0 R) (i : Fin 3)
    (hr : MeasurePreserving (reflectSmooth i) P P)
    {X : Finset Blk} (hX : IsPoly L 0 X) (hreg : Continuous (R (X.image (reflectBlock i))))
    (hc : ContDiff ℝ 9 (averagedR P (restrictSmooth σ hσ X) (R X)))
    (g m : ℂ) (c : ℝ) :
    let Y := X.image (reflectBlock i)
    extractR P (restrictSmooth σ hσ Y) (R Y) g m c (i.castAdd 3 + 2) =
      -extractR P (restrictSmooth σ hσ X) (R X) g m c (i.castAdd 3 + 2) := by
  intro Y
  let J (Z : Finset Blk) (f : Sm) := iteratedDeriv 2 (fun t : ℝ =>
    averagedR P (restrictSmooth σ hσ Z) (R Z) (t • restrictSmooth σ hσ Z f)) 0
  have hJ {f f' : Sm} (hf : reflectSmooth i f = f') : J Y f' = J X f := by
    exact congrArg (fun F : ℝ → ℂ => iteratedDeriv 2 F 0)
      (line_transform (R := R) (X := X) (Y := Y) hr (fun _ _ _ => by ext z; rfl)
        (fun φ => hs.reflection X hX i _ _ (BMS.relatedFields_reflect i X φ)) hreg hf)
  let f := crdF i (bar X i)
  let f' := crdF i (bar Y i)
  have hone : reflectSmooth i (cst 1) = cst 1 := by ext z; rfl
  have hcoord : reflectSmooth i (-f) = f' := by
    ext z
    change -((reflectE i z) i - bar X i) = z i - bar Y i
    simp [reflectE_apply, Y, BMS.bar_reflect, add_comm]
  have hboth : reflectSmooth i (cst 1 + -f) = cst 1 + f' := by
    rw [← hone, ← hcoord]
    ext z
    rfl
  have hmix : J Y (cst 1 + f') - J Y (cst 1) - J Y f' =
      -(J X (cst 1 + f) - J X (cst 1) - J X f) := by
    rw [hJ hboth, hJ hone, hJ hcoord]
    simpa only [J, ← map_add, ← map_neg] using BMS.mixedJet_neg hc
      (restrictSmooth σ hσ X (cst 1)) (restrictSmooth σ hσ X f)
  have hcard : Y.card = X.card := Finset.card_image_of_injective X (blockReflection i).injective
  simp only [extractR, BMS.remainderCoefficients_mixed, hcard, ← map_add]
  change _ * ((J Y (cst 1 + f') - J Y (cst 1) - J Y f') / 2) =
    -(_ * ((J X (cst 1 + f) - J X (cst 1) - J X f) / 2))
  rw [hmix, neg_div, mul_neg]

end

/-- The six extraction sums are independent of the level-zero block.
Each of the three mixed sums vanishes by reflection. -/
theorem probe_sums {L σ : ℕ} {hσ : 2 ≤ σ} (hL : 0 < L) (P : Measure Sm)
    (ht : ∀ a : Site, MeasurePreserving (shiftSmooth (fun i => (a i : ℝ))) P P)
    (hr : ∀ i, MeasurePreserving (reflectSmooth i) P P)
    (R : ∀ X : Finset Blk, BMS.Field σ hσ X → ℂ) (hs : RemainderSymmetry L 0 R)
    (hreg : ∀ X, IsPoly L 0 X → Continuous (R X))
    (hc : ∀ X, IsPoly L 0 X → ContDiff ℝ 9 (averagedR P (restrictSmooth σ hσ X) (R X)))
    (g m : ℂ) (c : ℝ) {x : Blk} (hx : x.lev = 0) :
    let a := fun X => extractR P (restrictSmooth σ hσ X) (R X) g m c
    (∀ j : Fin 6, ∑ X ∈ sm L x, a X j = ∑ X ∈ sm L FSp.Δ₀, a X j) ∧
    ∀ i : Fin 3, ∑ X ∈ sm L x, a X (i.castAdd 3 + 2) = 0 := by
  intro a
  have hsum (j : Fin 6) : ∑ X ∈ sm L x, a X j = ∑ X ∈ sm L FSp.Δ₀, a X j := by
    have hx' : translateBlock x.pos FSp.Δ₀ = x := by
      ext i <;> simp [translateBlock, FSp.Δ₀, hx]
    have hsm := (sm_translate hL x.pos FSp.Δ₀).trans (congrArg (sm L) hx')
    rw [← hsm, Finset.sum_image]
    swap
    · exact (Finset.image_injective (blockTranslation x.pos).injective).injOn
    refine Finset.sum_congr rfl fun X hX => ?_
    have hpoly : IsPoly L 0 X := ((mem_sm_iff hL).mp hX).1
    have hY : X.image (translateBlock x.pos) ∈ sm L x := hsm ▸ Finset.mem_image_of_mem _ hX
    have hYpoly := ((mem_sm_iff hL).mp hY).1
    rw [hx] at hYpoly
    exact congrFun (probe_translate hs x.pos (ht _) hpoly (hreg _ hYpoly) g m c) j
  refine ⟨hsum, fun i => ?_⟩
  rw [hsum]
  have hzero : reflectBlock i FSp.Δ₀ = FSp.Δ₀ := by ext j <;> simp [reflectBlock, FSp.Δ₀]
  have hsm := (sm_reflect hL i FSp.Δ₀).trans (congrArg (sm L) hzero)
  let b := fun X => a X (i.castAdd 3 + 2)
  have hneg : (∑ X ∈ sm L FSp.Δ₀, b X) = -(∑ X ∈ sm L FSp.Δ₀, b X) := by
    nth_rw 1 [← hsm, Finset.sum_image]
    swap
    · exact (Finset.image_injective (blockReflection i).injective).injOn
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun X hX => ?_
    have hpoly : IsPoly L 0 X := ((mem_sm_iff hL).mp hX).1
    have hY : X.image (reflectBlock i) ∈ sm L FSp.Δ₀ := hsm ▸ Finset.mem_image_of_mem _ hX
    exact probe_reflect hs i (hr i) hpoly (hreg _ ((mem_sm_iff hL).mp hY).1)
      (hc X hpoly) g m c
  change (∑ X ∈ sm L FSp.Δ₀, b X) = 0
  linear_combination (1 / 2 : ℂ) * hneg

end ConformalQFT.Lattice.Mesh
