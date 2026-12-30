import ConformalQFT.SpinUniquenessCircle

/-! A finite set of colors is constrained by identifying selected labels.
The admissible assignments form a subring of a product of copies of `𝔽₂`.
Evenness of every block means that the sum of all its incident colors is
zero for every such assignment. -/

namespace ConformalQFT.Lattice.Uniqueness.Tangle
open MeasureTheory Set Filter Topology
noncomputable section
set_option maxHeartbeats 1000000
variable {R A : Type} [Ring R] [Ring A] [Fintype R] [Fintype A]

def colors (H : Subring R) : Finset R := by
  classical
  exact Finset.univ.filter fun r => r ∈ H

@[simp] lemma mem_colors (H : Subring R) (r : R) : r ∈ colors H ↔ r ∈ H := by
  classical
  simp [colors]

@[simp] lemma colors_top : colors (⊤ : Subring R) = Finset.univ := by
  ext; simp

private lemma translate_sum (H : Subring R) (u : R) (hu : u ∈ H) (f : R → ℝ) :
    ∑ a ∈ colors H, f (a+u) = ∑ a ∈ colors H, f a := by
  refine Finset.sum_bij (fun a _ => a+u)
    (fun a ha => (mem_colors _ _).mpr (H.add_mem ((mem_colors _ _).mp ha) hu))
    (fun _ _ _ _ h => add_right_cancel h) ?_ (fun _ _ => rfl)
  intro b hb
  exact ⟨b-u, (mem_colors _ _).mpr (H.sub_mem ((mem_colors _ _).mp hb) hu),sub_add_cancel _ _⟩

lemma map_sum (H : Subring R) (g : R →+* A) (f : A → ℝ) :
    ((colors (H.map g)).card : ℝ) * (∑ r ∈ colors H, f (g r)) =
      ((colors H).card : ℝ) * (∑ a ∈ colors (H.map g), f a) := by
  calc
    _ = ∑ a ∈ colors (H.map g), ∑ r ∈ colors H, f (g r + a) := by
      rw [← nsmul_eq_mul,← Finset.sum_const]
      refine Finset.sum_congr rfl fun a ha => ?_
      obtain ⟨u,hu,rfl⟩ := (mem_colors _ _).mp ha
      simpa only [map_add] using (translate_sum H u hu (fun r => f (g r))).symm
    _ = _ := by
      rw [Finset.sum_comm,← nsmul_eq_mul,← Finset.sum_const]
      refine Finset.sum_congr rfl fun r hr => ?_
      simp_rw [add_comm (g r)]
      exact translate_sum _ _ (show g r ∈ H.map g from ⟨r,(mem_colors _ _).mp hr,rfl⟩) f

lemma map_nonneg (H : Subring R) (g : R →+* A) {f : A → ℝ}
    (h : 0 ≤ ∑ a ∈ colors (H.map g), f a) : 0 ≤ ∑ r ∈ colors H, f (g r) := by
  have hc : 0 < ((colors (H.map g)).card : ℝ) := Nat.cast_pos.mpr
    (Finset.card_pos.mpr ⟨0,(mem_colors _ _).mpr (zero_mem _)⟩)
  apply nonneg_of_mul_nonneg_right _ hc
  rw [map_sum]
  exact mul_nonneg (Nat.cast_nonneg _) h

variable {ι : Type} [DecidableEq ι]

/-- Dual characterization: the coefficient function has a nonnegative
sum on each partition into even blocks. The list of ports may repeat a
color label. -/
def Tests (P : Subring R) (S : Finset ι) (c : ι → R →+* Bit) (f : R → ℝ) :=
  ∀ H : Subring R, H ≤ P → (∀ r ∈ H, ∑ i ∈ S, c i r = 0) → 0 ≤ ∑ r ∈ colors H, f r

lemma Tests.pair {P : Subring R} {S : Finset ι} {c : ι → R →+* Bit} {f : R → ℝ}
    (h : Tests P S c f) {i j : ι} (hi : i ∈ S) (hj : j ∈ S.erase i) :
    Tests (P ⊓ (c i).eqLocus (c j)) ((S.erase i).erase j) c f := by
  intro H hH hsum
  refine h H (hH.trans inf_le_left) fun r hr => ?_
  have he : c i r = c j r := (show H ≤ (c i).eqLocus (c j) from hH.trans inf_le_right) hr
  rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase (S.erase i) _ hj, hsum r hr,
    add_zero,he,bit_twice]

lemma colors_equalizer (P : Subring R) (a b : R →+* Bit) :
    colors (P ⊓ a.eqLocus b) = (colors P).filter (fun r => a r = b r) := by
  ext
  simp

lemma angular_sum_rec (v : Plane) (P : Subring R) (S : Finset ι) (c : ι → R →+* Bit)
    (f : R → ℝ) (i : ι) (hi : i ∈ S) :
    S.card * (∑ r ∈ colors P, f r * angular v S (fun k => c k r)) =
      radiusSq v * ∑ j ∈ S.erase i, ∑ r ∈ colors (P ⊓ (c i).eqLocus (c j)),
        f r * angular v ((S.erase i).erase j) (fun k => c k r) := by
  rw [Finset.mul_sum]
  simp_rw [mul_left_comm (S.card:ℝ), angular_rec v S _ i hi, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [colors_equalizer,Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : c i r = c j r <;> simp [h,mul_left_comm]

lemma angular_nonneg (v : Plane) (P : Subring R) (S : Finset ι) (c : ι → R →+* Bit)
    (f : R → ℝ) (h : Tests P S c f) :
    0 ≤ ∑ r ∈ colors P, f r * angular v S (fun k => c k r) := by
  induction S using Finset.strongInductionOn generalizing P with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · have hf := h P le_rfl fun _ _ => by simp
      simp only [angular, Finset.prod_empty, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul,mul_one,← Finset.sum_mul]
      exact mul_nonneg hf (by positivity)
    · have hs : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i,hi⟩)
      apply nonneg_of_mul_nonneg_right _ hs
      rw [angular_sum_rec v P S c f i hi]
      refine mul_nonneg (radiusSq_nn v) (Finset.sum_nonneg fun j hj => ?_)
      exact ih _ (lt_of_le_of_lt (Finset.erase_subset _ _) (Finset.erase_ssubset hi))
        _ (h.pair hi hj)

end
end ConformalQFT.Lattice.Uniqueness.Tangle
