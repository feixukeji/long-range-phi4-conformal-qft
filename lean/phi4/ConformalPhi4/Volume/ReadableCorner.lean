import ConformalPhi4.Volume.Readable

/-! The corner operation preserves measurability on smooth restrictions,
even for a mark formed in a previous collision. -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} {k k' : Data A} {j : E3 → ℝ}
open FluctuationLaw

lemma Readable.relabel (hk : Readable A k) :
    Readable A (relabelRemainder P.L 0 1 k) := by
  intro β _ u Z hu
  unfold evalData relabelRemainder
  by_cases hz : IsPoly P.L 0 Z
  · simp only [dif_pos hz,layerFieldEquiv_restrictSmooth]
    refine hk β u _ ?_
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact hu y hy
  simp only [dif_neg hz]; exact measurable_const

lemma Readable.sub (hk : Readable A k) (hk' : Readable A k') : Readable A (k-k') :=
  fun β _ u Y hu => (hk β u Y hu).sub (hk' β u Y hu)

lemma Readable.add (hk : Readable A k) (hk' : Readable A k') : Readable A (k+k') :=
  fun β _ u Y hu => (hk β u Y hu).add (hk' β u Y hu)

theorem Readable.corner (hk : Readable A k) (hk' : Readable A k') (hc : A.Critical g m)
    (n : ℕ) (hj : Ward1.BC j) (a b : ℂ) : Readable A (Volume.corner A g m n j k k' a b) := by
  intro β _ u Z hu
  have := A.J.M.probability
  have hw : Measurable (weight A j) := by
    rw [weight_normalized A j]
    exact ((smearSource_measurable hj).complex_ofReal.sub_const _).cexp
  have ht (x : Blk) := A.trace_bound (X := {x}) (i := x.lev) (by simp)
  unfold evalData Volume.corner
  by_cases hz : IsPoly P.L 1 Z
  swap
  · simp only [if_neg hz]; exact measurable_const
  simp only [if_pos hz]
  apply readable_step
  · intro x
    by_cases hx : up (L := P.L) x ∈ Z
    · simp only [dif_pos hx,shrinkField_restrictSmooth]
      have h := hu.fine P.odd ε (Y := {x}) (by simpa using hx)
      exact ((h.read (mem_singleton_self _)).apply
        ((ht x).potential_regular MeasurableSet.univ _ _ _)).neg.cexp
    simp only [dif_neg hx]; exact measurable_const
  · intro Y
    by_cases hy : ∀ x ∈ Y, up (L := P.L) x ∈ Z
    · simp only [dif_pos hy,shrinkField_restrictSmooth]
      have h := (hu.fine P.odd ε hy).plus
      have hb := readable_regular (A := A) (regular_bulk hc n) _ _ _ h
      have he := (hb.add (((measurable_const (a := a)).mul (hw.comp measurable_snd)).mul
        (hk _ _ _ h))).add ((measurable_const (a := b)).mul (hk' _ _ _ h))
      simp only [evalData,map_add] at he
      exact he
    simp only [dif_neg hy]; exact measurable_const
  · intro x
    by_cases hx : up (L := P.L) x ∈ Z
    · simp only [dif_pos hx,shrinkField_restrictSmooth,localP]
      have h := hu.fine P.odd ε (Y := {x}) (by simpa using hx)
      have h₁ := h.plus.read (mem_singleton_self x)
      have h₂ := h.read (mem_singleton_self x)
      simp_rw [← map_add (restrictSmooth _ _ _)]
      exact ((h₁.apply ((ht x).potential_regular MeasurableSet.univ _ _ _)).neg.cexp).sub
        (((h₂.apply ((ht x).potential_regular MeasurableSet.univ _ _ _)).neg.cexp).comp measurable_fst)
    simp only [dif_neg hx]; exact measurable_const
  intro x hx W
  simp only [dif_pos hx,restrictField_restrictSmooth]
  exact measurable_const.add ((hu.read hx).apply ((ht x).extract_regular A.J.D P.odd _ W _))

theorem Readable.one (hk : Readable A k) (hc : A.Critical g m) (n : ℕ) (hj : Ward1.BC j) :
    Readable A (relabelRemainder P.L 0 1 (oneMark A g m n j k)) := by
  have hz : Readable A 0 := fun _ _ _ _ _ => measurable_const
  exact ((hk.corner hz hc n hj 1 0).sub (hk.corner hz hc n hj 0 0)).relabel

theorem Readable.merged (hk : Readable A k) (hk' : Readable A k') (hc : A.Critical g m)
    (n : ℕ) (hj : Ward1.BC j) :
    Readable A (relabelRemainder P.L 0 1 (merge A g m n j k k')) :=
  ((((hk.corner hk' hc n hj 1 1).sub (hk.corner hk' hc n hj 1 0)).sub
    (hk.corner hk' hc n hj 0 1)).add (hk.corner hk' hc n hj 0 0)).relabel

end
end ConformalPhi4.Volume
