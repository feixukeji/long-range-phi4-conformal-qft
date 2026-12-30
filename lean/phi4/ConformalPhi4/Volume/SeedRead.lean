import ConformalPhi4.Volume.Contact
import ConformalPhi4.Volume.SeriesLimit

/-! Ordinary formulas evaluated on smooth fields, with or without the
contact correction. The support can be larger than the anchor. -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} {B X : Finset Blk} {k : Data A}
open Polymer Extraction Ins Cluster

def plainV (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (φ : Sm) (x : Blk) :=
  Complex.exp (-evalData A (Limit.potentialAt A g m n) {x} φ)

def plainData (A : D.Dynamics P ε) (k : Data A) (φ : Sm) := fun Y => evalData A k Y φ

lemma read_plain (A : D.Dynamics P ε) (k : Data A) (φ : Sm) {Y : Finset Blk} (hy : Y ⊆ X) :
    Limit.readAt A k (restrictSmooth A.S.rg.σ A.S.rg.hσ X φ) Y = plainData A k φ Y := by
  rw [Limit.readAt,dif_pos hy,restrictField_restrictSmooth]; rfl

lemma read_unit (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (B X : Finset Blk) (φ : Sm) :
    evalData A (Limit.unitMark A g m n B) X φ =
      unitA (Tch P.L) X (plainV A g m n φ) (plainData A (A.bulkInput g m n) φ) B X :=
  unit_congr (fun _ hi => congrArg (fun z => Complex.exp (-z))
    (read_plain _ _ _ (singleton_subset_iff.mpr hi))) (fun _ hy => read_plain _ _ _ hy) _

lemma read_join (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (B X : Finset Blk) (k : Data A) (φ : Sm) :
    evalData A (Limit.contact A g m n B k) X φ =
      joinAt (Tch P.L) B (plainV A g m n φ) (plainData A (A.bulkInput g m n) φ)
        (plainData A k φ) X := by
  unfold evalData Limit.contact
  rw [join_eq subset_rfl]
  exact join_congr (fun _ hi => congrArg (fun z => Complex.exp (-z))
    (read_plain _ _ _ (singleton_subset_iff.mpr hi))) (fun _ hy => read_plain _ _ _ hy)
      (fun _ hy => read_plain _ _ _ hy) _

lemma OnBlocks.mono {β : Type} [MeasurableSpace β] {u : β → Sm} (h : OnBlocks X u)
    {Y : Finset Blk} (hy : Y ⊆ X) : OnBlocks Y u := fun _ hi => h _ (hy hi)

lemma OnBlocks.potential {β : Type} [MeasurableSpace β] {u : β → Sm} (h : OnBlocks X u)
    (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) {x : Blk} (hx : x ∈ X) :
    Measurable fun t => plainV A g m n (u t) x :=
  ((h.read hx).apply ((A.trace_bound (X := {x}) (i := x.lev) (by simp)).potential_regular
    MeasurableSet.univ _ _ _)).neg.cexp

theorem readable_unit (hc : A.Critical g m) (n : ℕ) (B : Finset Blk) :
    Readable A (Limit.unitMark A g m n B) := by
  intro β _ u X hu
  simp only [read_unit]
  have hr : Readable A (A.bulkInput g m n) := readable_regular (regular_bulk hc n)
  refine Finset.measurable_sum _ fun C hC => Measurable.mul
    (Finset.measurable_prod _ fun i hi => hu.potential _ _ _ _ ?_)
    (Finset.measurable_prod _ fun Y hy => hr β u Y (hu.mono ?_))
  · rw [← (mem_filter.mp hC).2]; exact mem_union_left _ (mem_sdiff.mp hi).1
  exact (mem_fams.mp (mem_filter.mp (mem_filter.mp hC).1).1).1 Y hy

theorem readable_join (hc : A.Critical g m) (n : ℕ) (B : Finset Blk) (hk : Readable A k) :
    Readable A (Limit.contact A g m n B k) := by
  intro β _ u X hu
  simp only [read_join]
  have hr : Readable A (A.bulkInput g m n) := readable_regular (regular_bulk hc n)
  refine Finset.measurable_sum _ fun Y hy => Measurable.mul ?_
    (Finset.measurable_sum _ fun C hC => Measurable.mul
      (Finset.measurable_prod _ fun i hi => hu.potential _ _ _ _ ?_)
      (Finset.measurable_prod _ fun Z hz => ?_))
  · split
    · exact measurable_const
    exact hk β u Y (hu.mono (mem_powerset.mp hy))
  · have he := (mem_filter.mp hC).2
    exact sdiff_subset (show i ∈ X \ Y by
      rw [← he]; exact mem_union_left _ (mem_sdiff.mp hi).1)
  have hs := (mem_fams.mp (mem_filter.mp (mem_filter.mp hC).1).1).1 Z hz
  by_cases h : Apart (Tch P.L) Y Z
  · simp only [outside,if_pos h]; exact hr β u Z (hu.mono (hs.trans sdiff_subset))
  simp only [outside,if_neg h]; exact measurable_const

def ValidOn (A : D.Dynamics P ε) (k : Data A) :=
  ∀ X, ¬ Level X → ∀ φ, evalData A k X φ = 0

theorem unit_level {K : Finset Blk → ℂ} {L : ℕ} {Λ : Finset Blk} {v : Blk → ℂ}
    (hb : Level B) (hk : ∀ Y, K Y ≠ 0 → Level Y) (hu : unitA (Tch L) Λ v K B X ≠ 0) : Level X := by
  obtain ⟨C,hC,h⟩ := exists_ne_zero_of_sum_ne_zero hu
  rw [← (mem_filter.mp hC).2]
  intro x hx
  rcases mem_union.mp hx with hx|hx
  · exact hb x hx
  obtain ⟨Y,hY,hy⟩ := mem_U.mp hx
  exact hk Y (fun hh => right_ne_zero_of_mul h (prod_eq_zero hY hh)) x hy

lemma valid_bulk (hc : A.Critical g m) (n : ℕ) (φ : Sm) :
    ∀ Y, plainData A (A.bulkInput g m n) φ Y ≠ 0 → Level Y := by
  intro Y h
  exact by_contra fun ht => h (stepInputK_supported (A.J.D.C:E3 → ℝ) (u := A.input g m n)
    (hc.adm n).support Y (fun hh => ht hh.2) _)

lemma valid_unit (hc : A.Critical g m) (n : ℕ) (hb : Level B) :
    ValidOn A (Limit.unitMark A g m n B) := by
  intro X hx φ
  rw [read_unit]; exact by_contra fun h => hx (unit_level hb (valid_bulk hc n φ) h)

lemma valid_join (hc : A.Critical g m) (n : ℕ) (hb : Level B) (hk : ValidOn A k) :
    ValidOn A (Limit.contact A g m n B k) := by
  intro X hx φ
  rw [read_join]
  by_contra h
  obtain ⟨Y,hy,hY⟩ := exists_ne_zero_of_sum_ne_zero h
  have hv : Level Y := by
    by_contra he
    exact left_ne_zero_of_mul hY (by simp [plainData,hk _ he _])
  have hw : Level (X \ Y) := by
    refine unit_level (B := B \ Y) (fun x hx => hb x (mem_sdiff.mp hx).1) ?_
      (right_ne_zero_of_mul hY)
    intro Z hz
    exact valid_bulk hc n φ Z fun h0 => hz (by simp [outside,h0])
  exact hx fun x h => (Classical.em (x ∈ Y)).elim (hv x) (fun hn => hw x (mem_sdiff.mpr ⟨h,hn⟩))

end
end ConformalPhi4.Volume
