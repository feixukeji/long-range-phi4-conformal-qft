import ConformalQFT.Griffiths

/-! Decompose a free volume into disjoint exterior and interior coordinates.
Both orientations of a crossing edge contribute to the exterior field. -/

namespace ConformalQFT.Lattice.SpinConditional

open MeasureTheory Set Griffiths
open scoped BoundedContinuousFunction

noncomputable section

variable {D E : Finset Site}

def join (hd : Disjoint D E) : Space D × Space E ≃ᵐ Space (D ∪ E) :=
  MeasurableEquiv.piFinsetUnion (fun _ => ℝ) hd

lemma join_preserving (hd : Disjoint D E) : MeasurePreserving (join hd) volume volume :=
  volume_preserving_piFinsetUnion (fun _ => ℝ) hd

def left (D E : Finset Site) (i : D) : ↥(D ∪ E) :=
  ⟨i.val, Finset.mem_union.mpr (.inl i.property)⟩

def right (D E : Finset Site) (j : E) : ↥(D ∪ E) :=
  ⟨j.val, Finset.mem_union.mpr (.inr j.property)⟩

lemma join_left (hd : Disjoint D E) (u : Space D) (v : Space E) (i : D) :
    join hd (u,v) (left D E i) = u i :=
  Equiv.piFinsetUnion_left (fun _ => ℝ) hd i.property (left D E i).property

lemma join_right (hd : Disjoint D E) (u : Space D) (v : Space E) (i : E) :
    join hd (u,v) (right D E i) = v i :=
  Equiv.piFinsetUnion_right (fun _ => ℝ) hd i.property (right D E i).property

lemma replace_join (hd : Disjoint D E) (u : Space D) (v : Space E) :
    replace (D ∪ E) 0 (join hd (u,v)) = replace E (replace D 0 u) v := by
  ext z
  by_cases hz : z ∈ E
  · rw [replace, dif_pos (Finset.mem_union.mpr (.inr hz)), replace, dif_pos hz]
    exact join_right hd u v ⟨z, hz⟩
  · by_cases hz' : z ∈ D
    · rw [replace, dif_pos (Finset.mem_union.mpr (.inl hz')), replace, dif_neg hz,
        replace, dif_pos hz']
      exact join_left hd u v ⟨z, hz'⟩
    · simp [replace, hz, hz']

lemma sum_join (hd : Disjoint D E) (f : ↥(D ∪ E) → ℝ) :
    (∑ i, f i) = (∑ i : D, f (left D E i)) + ∑ i : E, f (right D E i) := by
  rw [← (Equiv.Finset.union D E hd).sum_comp f, Fintype.sum_sum_type]
  rfl

lemma outside_sum (s : ℝ) (hd : Disjoint D E) (u : Space D) (x : Site) :
    ∑' y, outside s E (replace D 0 u) x y = ∑ j : D, coupling s (x-j.val) * u j := by
  rw [tsum_eq_sum (s := D) (fun y hy => by simp [outside, replace, hy]),
    ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he := Finset.disjoint_left.mp hd j.property
  simp [outside, replace, he, j.property]

lemma cross_sum (s : ℝ) (u : Space D) (v : Space E) :
    (∑ i : D, ∑ j : E, J s (left D E i) (right D E j) * u i * v j) +
    (∑ j : E, ∑ i : D, J s (right D E j) (left D E i) * v j * u i) =
      ∑ j : E, v j * ∑ i : D, coupling s (j.val-i.val) * u i := by
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : coupling s (i.val-j.val) = coupling s (j.val-i.val) := by
    rw [← coupling_even s (i.val-j.val), neg_sub]
  simp only [J, left, right, he]
  ring

lemma conditional_log (s g m h : ℝ) (hd : Disjoint D E) (u : Space D) (v : Space E) :
    -energy s g m h E (replace D 0 u) v =
      logW s g m h v + ∑ j : E, v j * ∑ i : D, coupling s (j.val-i.val) * u i := by
  rw [← logW_eq, energy, energy]
  have hz (x : Site) : (∑' y, outside s E 0 x y) = 0 := by simp [outside]
  simp only [hz, add_zero, outside_sum s hd]
  simp only [neg_add, ← Finset.sum_neg_distrib, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Factorization before normalization; the second factor contains the full
field on `E` due to the frozen spins on `D`. -/
lemma weight_join (s g m h : ℝ) (hd : Disjoint D E) (u : Space D) (v : Space E) :
    W s g m h (join hd (u,v)) =
      W s g m h u * Real.exp (-energy s g m h E (replace D 0 u) v) := by
  rw [W, W, ← Real.exp_add, conditional_log s g m h hd, ← cross_sum]
  congr 1
  rw [logW, sum_join hd]
  simp only [sum_join hd, join_left, join_right, logW, Finset.sum_add_distrib]
  simp only [J, left, right]
  ring

def update (s g m h : ℝ) (E : Finset Site) (f : Spin →ᵇ ℝ) (σ : Spin) :=
  ∫ t, f (replace E σ t) ∂specification s g m h E σ

lemma update_replace (s g m h : ℝ) (E : Finset Site) (f : Spin →ᵇ ℝ)
    (σ : Spin) (v : Space E) :
    update s g m h E f (replace E σ v) = update s g m h E f σ := by
  have he (x y : Site) : outside s E (replace E σ v) x y = outside s E σ x y := by
    by_cases hy : y ∈ E <;> simp [outside, replace, hy]
  have hr (t : Space E) : replace E (replace E σ v) t = replace E σ t := by
    ext x
    by_cases hx : x ∈ E <;> simp [replace, hx]
  simp only [update, specification, energy, he, hr]

end
end ConformalQFT.Lattice.SpinConditional
