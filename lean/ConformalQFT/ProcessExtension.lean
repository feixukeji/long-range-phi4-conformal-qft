import ConformalQFT.Definitions
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Extension of consistent real finite-dimensional laws to the full product. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ConformalQFT.Process

variable {T : Type}

/-- Compact bases suffice for the finite intersection argument even though the
cylinders themselves are usually not compact. -/
private lemma cylinders_nonempty (s : ℕ → Finset T) (K : ∀ n, Set (s n → ℝ))
    (hc : ∀ n, IsCompact (K n))
    (h : ∀ n : ℕ, ∃ f : T → ℝ, ∀ j ≤ n, (s j).restrict f ∈ K j) :
    ∃ f : T → ℝ, ∀ j, (s j).restrict f ∈ K j := by
  choose f hf using h
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have ht (i : T) : ∃ a : ℝ, (∃ n, i ∈ s n) →
      Tendsto (fun n => f n i) (u : Filter ℕ) (𝓝 a) := by
    by_cases hi : ∃ n, i ∈ s n
    · obtain ⟨j, hj⟩ := hi
      let e := fun g : s j → ℝ => g ⟨i, hj⟩
      have hm : e '' K j ∈ u.map (fun n => f n i) := by
        exact hu (mem_of_superset (Ici_mem_atTop j)
          (fun n hn => ⟨(s j).restrict (f n), hf n j hn, rfl⟩))
      obtain ⟨a, -, ha⟩ := ((hc j).image (continuous_apply (⟨i, hj⟩ : s j))).ultrafilter_le_nhds'
        _ hm
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h' => (hi h').elim⟩
  choose g hg using ht
  refine ⟨g, fun j => ?_⟩
  have hl : Tendsto (fun n => (s j).restrict (f n)) (u : Filter ℕ) (𝓝 ((s j).restrict g)) :=
    tendsto_pi_nhds.mpr fun i => hg i ⟨j, i.property⟩
  exact (hc j).isClosed.mem_of_tendsto hl
    ((eventually_atTop.2 ⟨j, fun n hn => hf n j hn⟩).filter_mono hu)

variable {P : (s : Finset T) → Measure (s → ℝ)} [∀ s, IsProbabilityMeasure (P s)]

private lemma content_tendsto_zero
    (hP : IsProjectiveMeasureFamily (α := fun _ => ℝ) P)
    {A : ℕ → Set (T → ℝ)}
    (hm : ∀ n, A n ∈ measurableCylinders (fun _ : T => ℝ))
    (ha : Antitone A) (he : ⋂ n, A n = ∅) :
    Tendsto (fun n => projectiveFamilyContent hP (A n)) atTop (𝓝 0) := by
  choose s S hS hA using fun n => (mem_measurableCylinders _).mp (hm n)
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  obtain ⟨δ, hd, hδ⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ℕ
  choose K hK hc hk using fun n => (hS n).exists_isCompact_sdiff_lt
    (measure_ne_top (P (s n)) _) (ENNReal.coe_pos.mpr (hd n)).ne'
  let B := fun n => cylinder (α := fun _ : T => ℝ) (s n) (S n \ K n)
  have mb (n : ℕ) : MeasurableSet (S n \ K n) := (hS n).diff (hc n).measurableSet
  have hB (n : ℕ) : B n ∈ measurableCylinders (fun _ : T => ℝ) :=
    cylinder_mem_measurableCylinders _ _ (mb n)
  by_contra h
  have hfin (n : ℕ) : ∃ f : T → ℝ, ∀ j ≤ n, (s j).restrict f ∈ K j := by
    by_contra hn
    apply h
    refine eventually_atTop.mpr ⟨n, fun m hmn => ?_⟩
    let I := Finset.range (n + 1)
    have hs : A m ⊆ ⋃ j ∈ I, B j := by
      intro f hf
      by_contra hf'
      apply hn
      refine ⟨f, fun j hj => ?_⟩
      have hfA := ha (hj.trans hmn) hf
      rw [hA, mem_cylinder] at hfA
      exact by_contra fun hk' => hf' (mem_iUnion₂.mpr
        ⟨j, Finset.mem_range_succ_iff.mpr hj, hfA, hk'⟩)
    have hb := isSetRing_measurableCylinders.biUnion_mem I (fun j _ => hB j)
    refine (projectiveFamilyContent_mono hP (hm m) hb hs).trans ?_
    refine (addContent_biUnion_le isSetRing_measurableCylinders (fun j _ => hB j)).trans ?_
    refine le_trans (Finset.sum_le_sum (g := fun j => (δ j : ℝ≥0∞)) ?_) ?_
    · intro j _
      unfold B
      rw [projectiveFamilyContent_cylinder hP (mb j)]
      exact (hk j).le
    · exact (ENNReal.sum_le_tsum I).trans hδ.le
  obtain ⟨f, hf⟩ := cylinders_nonempty s K hc hfin
  have hfA : f ∈ ⋂ n, A n := mem_iInter.mpr fun n => by
    rw [hA, mem_cylinder]
    exact hK n (hf n)
  rw [he] at hfA
  exact hfA

/-- Kolmogorov extension for real coordinates, with an arbitrary index set. -/
theorem exists_projective_limit (hP : IsProjectiveMeasureFamily (α := fun _ => ℝ) P) :
    ∃ μ : Measure (T → ℝ), IsProjectiveLimit μ P := by
  have hσ : (projectiveFamilyContent hP).IsSigmaSubadditive :=
    isSigmaSubadditive_of_addContent_iUnion_eq_tsum isSetRing_measurableCylinders
      fun _ hf hU hd => addContent_iUnion_eq_sum_of_tendsto_zero isSetRing_measurableCylinders
        _ (fun _ _ => projectiveFamilyContent_ne_top hP) (fun _ => content_tendsto_zero hP)
        hf hU hd
  refine ⟨(projectiveFamilyContent hP).measure isSetSemiring_measurableCylinders
    generateFrom_measurableCylinders.ge hσ, fun I => ?_⟩
  ext s hs
  rw [Measure.map_apply (Finset.measurable_restrict I) hs, AddContent.measure_eq,
    ← cylinder, projectiveFamilyContent_cylinder hP hs]
  · exact generateFrom_measurableCylinders.symm
  · exact cylinder_mem_measurableCylinders _ _ hs

end ConformalQFT.Process
