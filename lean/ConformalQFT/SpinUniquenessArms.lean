import ConformalQFT.SpinUniquenessBonds

/-! The finite-volume branching bound. Freeing the identifications at
one vertex gives more possible colorings of the terminal edges. At a
branch this gives at least two independent extra terminal colorings.
Centered real contrasts on different branches are orthogonal. -/

namespace ConformalQFT.Lattice.Uniqueness.Tangle
open MeasureTheory Set Filter Topology
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000

variable {Y I : Type} [Fintype Y]

def oddAt (T : Finset Y) (u : Y → Bit) := ∑ i ∈ T, u i

def branch (T : Finset Y) (H K : Subring (Y → Bit)) :=
  ∃ u ∈ K, ∃ v ∈ K, oddAt T u = 1 ∧ oddAt T v = 1 ∧
    ¬ ∃ z ∈ H, ∀ i ∈ T, (u + v) i = z i

def root (H : Subring (Y → Bit)) (y : Y) := (Quotient.mk (partition H) y).out

omit [Fintype Y] in
lemma root_rel (H : Subring (Y → Bit)) (y : Y) : (partition H).r (root H y) y :=
  Quotient.eq.mp (Quotient.out_eq _)

lemma root_mem (H : Subring (Y → Bit)) (u : Y → Bit) : u ∘ root H ∈ H := by
  refine (compatible_iff _ _).mp fun i j h => ?_
  exact congrArg (fun x : Quotient (partition H) => u x.out) (Quotient.eq.mpr h)

omit [Fintype Y] in
lemma root_fixed (H : Subring (Y → Bit)) (i : Y) : root H (root H i) = root H i :=
  congrArg Quotient.out (Quotient.eq.mpr (root_rel H i))

def centered (H : Subring (Y → Bit)) (u : Y → Bit) := u + u ∘ root H

omit [Fintype Y] in
lemma centered_zero (H : Subring (Y → Bit)) (u : Y → Bit) (i : Y) :
    centered H u (root H i) = 0 := by simp [centered,root_fixed,bit_twice]

lemma rooted_pair {T : Finset Y} {H K : Subring (Y → Bit)} (hsub : H ≤ K)
    (he : ∀ u ∈ H, oddAt T u = 0) (h : branch T H K) :
    ∃ u ∈ K, ∃ v ∈ K, (∀ i, u (root H i) = 0) ∧ (∀ i, v (root H i) = 0) ∧
      oddAt T u = 1 ∧ oddAt T v = 1 ∧ ∃ i ∈ T, u i ≠ v i := by
  obtain ⟨u,hu,v,hv,ho,hp,hne⟩ := h
  have ha (x : Y → Bit) : oddAt T (centered H x) = oddAt T x := by
    have ht := he _ (root_mem H x)
    unfold oddAt at *
    simp only [centered, Pi.add_apply,Finset.sum_add_distrib,ht,add_zero]
  refine ⟨centered H u,K.add_mem hu (hsub (root_mem H u)),
    centered H v,K.add_mem hv (hsub (root_mem H v)),centered_zero _ _,centered_zero _ _,
    (ha _).trans ho,(ha _).trans hp,?_⟩
  by_contra! hn
  refine hne ⟨_,H.add_mem (root_mem H u) (root_mem H v),fun i hi => ?_⟩
  have ht := hn i hi
  simp only [centered,Pi.add_apply,Function.comp_apply] at ht ⊢
  calc
    u i + v i = (u i + u (root H i)) + (v i + u (root H i)) := by
      rw [add_add_add_comm,bit_twice,add_zero]
    _ = _ := by rw [ht,add_add_add_comm,bit_twice,zero_add,add_comm]

def realBit (a : Bit) : ℝ := if a = 1 then 1 else 0

def size (T : Finset Y) (u : Y → Bit) := ∑ i ∈ T, realBit (u i)

omit [Fintype Y] in
lemma size_pos {T : Finset Y} {u : Y → Bit} (h : oddAt T u = 1) : 0 < size T u := by
  have he : ∃ i ∈ T, u i = 1 := by
    by_contra! hn
    have : oddAt T u = 0 := Finset.sum_eq_zero fun i hi => (bit_cases _).resolve_right (hn i hi)
    exact zero_ne_one (this.symm.trans h)
  obtain ⟨i,hi,hu⟩ := he
  refine lt_of_lt_of_le (a := 0) (b := realBit (u i)) (by simp [hu,realBit])
    (Finset.single_le_sum (f := fun j => realBit (u j)) ?_ hi)
  intro j _
  unfold realBit
  split <;> norm_num

def contrast (T : Finset Y) (u v : Y → Bit) (i : Y) :=
  size T v * realBit (u i) - size T u * realBit (v i)

omit [Fintype Y] in
lemma contrast_sum (T : Finset Y) (u v : Y → Bit) : ∑ i ∈ T, contrast T u v i = 0 := by
  simp only [contrast,Finset.sum_sub_distrib,← Finset.mul_sum,size]
  ring

omit [Fintype Y] in
lemma contrast_ne {T : Finset Y} {u v : Y → Bit}
    (hu : oddAt T u = 1) (hv : oddAt T v = 1) (hne : ∃ i ∈ T, u i ≠ v i) :
    ∃ i ∈ T, contrast T u v i ≠ 0 := by
  obtain ⟨i,hi,h⟩ := hne
  refine ⟨i,hi,?_⟩
  rcases bit_cases (u i) with ha|ha <;> rcases bit_cases (v i) with hb|hb <;>
    simp [contrast,realBit,ha,hb,(size_pos hu).ne',(size_pos hv).ne'] at h ⊢

omit [Fintype Y] in
lemma compat_mul {H : Subring (Y → Bit)} {u v : Y → Bit} {i j : Y}
    (hu : ∀ y, u (root H y) = 0) (hv : ∀ y, v (root H y) = 0)
    (hm : (u - fun _ => u j) * (v - fun _ => v i) ∈ H) (y : Y) :
    realBit (u y) * realBit (v y) =
      realBit (u j) * realBit (v y) + realBit (v i) * realBit (u y) := by
  have ht := root_rel H y _ hm
  simp only [Pi.mul_apply,Pi.sub_apply,hu,hv] at ht
  have haux (a b c d : Bit) (h : (0-a)*(0-b) = (c-a)*(d-b)) :
      realBit c * realBit d = realBit a * realBit d + realBit b * realBit c := by
    rcases bit_cases a with rfl|rfl <;> rcases bit_cases b with rfl|rfl <;>
      rcases bit_cases c with rfl|rfl <;> rcases bit_cases d with rfl|rfl <;>
      simp [realBit] at h ⊢
  exact haux _ _ _ _ ht

omit [Fintype Y] in
lemma orthogonal_contrasts (T : Finset Y) {i j : Y} {H K L : Subring (Y → Bit)}
    (hm : ∀ u ∈ K, ∀ v ∈ L, (u - fun _ => u j) * (v - fun _ => v i) ∈ H)
    {u v a b : Y → Bit} (hu : u ∈ K) (hv : v ∈ K) (ha : a ∈ L) (hb : b ∈ L)
    (h0 : ∀ y, u (root H y) = 0) (h1 : ∀ y, v (root H y) = 0)
    (h2 : ∀ y, a (root H y) = 0) (h3 : ∀ y, b (root H y) = 0) :
    ∑ y ∈ T, contrast T u v y * contrast T a b y = 0 := by
  have he (y : Y) : contrast T u v y * contrast T a b y =
      contrast T u v j * contrast T a b y + contrast T a b i * contrast T u v y := by
    unfold contrast
    linear_combination
      size T v * size T b * compat_mul h0 h2 (hm u hu a ha) y -
      size T v * size T a * compat_mul h0 h3 (hm u hu b hb) y -
      size T u * size T b * compat_mul h1 h2 (hm v hv a ha) y +
      size T u * size T a * compat_mul h1 h3 (hm v hv b hb) y
  simp_rw [he,Finset.sum_add_distrib,← Finset.mul_sum,contrast_sum,mul_zero,add_zero]

/-- The number of disjoint fused regions whose removal frees at least
two independent terminal colors is bounded by the number of terminals. -/
theorem branch_bound [Fintype I] (T : Finset Y) (H : Subring (Y → Bit))
    (K : I → Subring (Y → Bit)) (c : I → Y)
    (hsub : ∀ i, H ≤ K i) (he : ∀ u ∈ H, oddAt T u = 0)
    (hm : ∀ i j : I, i ≠ j → ∀ u ∈ K i, ∀ v ∈ K j,
      (u - fun _ => u (c j)) * (v - fun _ => v (c i)) ∈ H)
    (hb : ∀ i, branch T H (K i)) :
    Fintype.card I ≤ T.card := by
  choose u hu v hv h0 h1 h2 h3 hn using fun i => rooted_pair (hsub i) he (hb i)
  let F (i : I) (y : T) := contrast T (u i) (v i) y.val
  have hins (i j : I) (h : i ≠ j) : (∑ y : T, F i y * F j y) = 0 := by
    rw [Finset.sum_coe_sort T (fun y => contrast T (u i) (v i) y * contrast T (u j) (v j) y)]
    exact orthogonal_contrasts T (hm i j h) (hu i) (hv i) (hu j) (hv j) (h0 i) (h1 i) (h0 j) (h1 j)
  have hpos (i : I) : 0 < ∑ y : T, F i y * F i y := by
    obtain ⟨y,hy,h⟩ := contrast_ne (h2 i) (h3 i) (hn i)
    exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
      ⟨⟨y,hy⟩, Finset.mem_univ _,mul_self_pos.mpr h⟩
  have hl : LinearIndependent ℝ F := by
    refine Fintype.linearIndependent_iff.mpr fun w hw i => ?_
    have hh (y : T) := congrFun hw y
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hh
    have ht : (∑ j, w j * ∑ y : T, F j y * F i y) = 0 := by
      simp_rw [Finset.mul_sum,← mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul,hh,zero_mul,Finset.sum_const_zero]
    rw [Finset.sum_eq_single i] at ht
    · exact (mul_eq_zero.mp ht).resolve_right (hpos i).ne'
    · exact fun j _ hj => by rw [hins j i hj,mul_zero]
    · simp
  simpa using hl.fintype_card_le_finrank

end
end ConformalQFT.Lattice.Uniqueness.Tangle
