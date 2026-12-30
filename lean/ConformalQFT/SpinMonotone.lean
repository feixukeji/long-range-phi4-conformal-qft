import ConformalQFT.SpinMonotoneCompare

/-! Monotonicity and translation of all finite-volume spin correlations. -/

namespace ConformalQFT.Lattice

open MeasureTheory Set

namespace Griffiths

noncomputable section

def shiftSites (E : Finset Site) (a : Site) : E ≃ ↥(E.image (· + a)) :=
  Equiv.ofBijective (fun i => ⟨i.val + a, Finset.mem_image.mpr ⟨i.val, i.property, rfl⟩⟩) (by
    constructor
    · intro i j h
      exact Subtype.ext (add_right_cancel (congrArg (fun z => z.val) h))
    · rintro ⟨y, hy⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨⟨x, hx⟩, rfl⟩)

def shiftSpace (E : Finset Site) (a : Site) : Space E ≃ᵐ Space (E.image (· + a)) :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) (shiftSites E a)

lemma shift_volume (E : Finset Site) (a : Site) :
    MeasurePreserving (shiftSpace E a) volume volume :=
  volume_measurePreserving_piCongrLeft (fun _ => ℝ) (shiftSites E a)

lemma shift_apply (E : Finset Site) (a : Site) (t : Space E) (i : E) :
    shiftSpace E a t (shiftSites E a i) = t i :=
  MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) (shiftSites E a) t i

lemma shift_obs (E : Finset Site) (a : Site) (t : Space E) {n : ℕ} (x : Fin n → Site) :
    obs (E.image (· + a)) (fun i => x i + a) (shiftSpace E a t) = obs E x t := by
  refine Finset.prod_congr rfl fun i _ => ?_
  have he : x i + a ∈ E.image (· + a) ↔ x i ∈ E := by simp
  by_cases hi : x i ∈ E
  · rw [replace, dif_pos (he.mpr hi), replace, dif_pos hi]
    exact shift_apply E a t ⟨x i, hi⟩
  · simp only [replace, dif_neg hi, dif_neg (mt he.mp hi), Pi.zero_apply]

lemma shift_weight (s g m h : ℝ) (E : Finset Site) (a : Site) (t : Space E) :
    W s g m h (shiftSpace E a t) = W s g m h t := by
  have hJ (i j : E) : J s (shiftSites E a i) (shiftSites E a j) = J s i j := by
    change coupling s (i.val + a - (j.val + a)) / 2 = _
    rw [add_sub_add_right_eq_sub]
    rfl
  unfold W logW
  congr 1
  symm
  refine Fintype.sum_equiv (shiftSites E a) _ _ fun i => ?_
  rw [shift_apply]
  congr 1
  exact Fintype.sum_equiv (shiftSites E a) _ _ fun j => by rw [hJ, shift_apply]

lemma shift_partition (s g m h : ℝ) (E : Finset Site) (a : Site) :
    partition s g m h (E.image (· + a)) = partition s g m h E := by
  rw [partition, ← (shift_volume E a).integral_comp']
  simp only [shift_weight, partition]

lemma shift_moment (s g m h : ℝ) (E : Finset Site) (a : Site) {n : ℕ} (x : Fin n → Site) :
    moment s g m h (E.image (· + a)) (fun i => x i + a) = moment s g m h E x := by
  rw [moment, ← (shift_volume E a).integral_comp']
  simp only [shift_weight, shift_obs, moment]

end
end Griffiths

open Griffiths

theorem finite_mono {s g m h h' : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g)
    (hh : 0 ≤ h) (hle : h ≤ h') {E F : Finset Site} (hEF : E ⊆ F)
    (n : ℕ) (x : Fin n → Site) :
    (∫ σ, ∏ i, σ (x i) ∂finiteLaw s g m h E) ≤ (∫ σ, ∏ i, σ (x i) ∂finiteLaw s g m h' F) := by
  rw [law_moment, law_moment, div_le_div_iff₀ (partition_pos hs hg m h E) (partition_pos hs hg m h' F)]
  exact compare_boxes hs hg m hh hle hEF x

theorem finite_translate {s g m h : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (h₀ : 0 ≤ h)
    (E : Finset Site) (a : Site) (n : ℕ) (x : Fin n → Site) :
    (∫ σ, ∏ i, σ (x i + a) ∂finiteLaw s g m h (E.image (· + a))) =
      ∫ σ, ∏ i, σ (x i) ∂finiteLaw s g m h E := by
  have hP := (finite_correlation (m := m) hs hg h₀ E).1
  rw [law_moment s g m h _ (fun i => x i + a), law_moment, shift_moment, shift_partition]

end ConformalQFT.Lattice
