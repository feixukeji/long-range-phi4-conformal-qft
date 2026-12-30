import ConformalQFT.SpinUniquenessSwitch

/-! Simultaneous switching on a finite graph with fixed edge multiplicities.
Each point `v` has a finite set `I v` of incident half-edges. A shared
color variable can label both ends of an edge, while a source can have
fixed color. No simplicity or degree bound is required. -/

namespace ConformalQFT.Lattice.Uniqueness.Tangle
open MeasureTheory Set Filter Topology
noncomputable section
open scoped Classical
set_option maxHeartbeats 1300000
variable {V X : Type} [Fintype V] [Fintype X] {I : V → Type} [∀ v, Fintype (I v)]

abbrev Label (I : V → Type) := (v : V) → I v → Bit
abbrev Wiring (I : V → Type) := (v : V) → Setoid (I v)

def valid (P : Wiring I) := ∀ v, evenBlocks (P v)
def agrees (P : Wiring I) (u : Label I) := ∀ v, compatible (P v) (u v)
def admissible (P : Wiring I) (u : Label I) := ∀ v, allows (P v) (u v)

lemma compatible_add {ι : Type} (P : Setoid ι) {u v : ι → Bit}
    (hu : compatible P u) (hv : compatible P v) : compatible P (u+v) := by
  intro i j h
  rw [Pi.add_apply,Pi.add_apply,hu i j h,hv i j h]

lemma allows_add {ι : Type} [Fintype ι] (P : Setoid ι) {u v : ι → Bit}
    (hu : allows P u) (hv : allows P v) : allows P (u+v) := by
  intro z hz
  simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,hu z hz,hv z hz,add_zero]

omit [Fintype V] [∀ v, Fintype (I v)] in
lemma agrees.add {P : Wiring I} {u v : Label I} (hu : agrees P u) (hv : agrees P v) :
    agrees P (u+v) := fun i => compatible_add _ (hu i) (hv i)

omit [Fintype V] in
lemma admissible.add {P : Wiring I} {u v : Label I}
    (hu : admissible P u) (hv : admissible P v) :
    admissible P (u+v) := fun i => allows_add _ (hu i) (hv i)

omit [Fintype V] [∀ v, Fintype (I v)] in
lemma label_twice (u : Label I) : u + u = 0 := by
  funext v i
  exact bit_twice _

private lemma expand {J : V → Type} [∀ v, Fintype (J v)]
    (w : ∀ v, J v → ℝ) (A : ∀ v, J v → X → Prop) (F : X → ℝ) :
    (∑ x, F x * ∏ v, ∑ i, if A v i x then w v i else 0) =
      ∑ j : ∀ v, J v, (∏ v, w v (j v)) *
        ∑ x, @ite ℝ (∀ v, A v (j v) x) (Classical.propDecidable _) (F x) 0 := by
  simp_rw [Fintype.prod_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases h : ∀ v, A v (j v) x
  · rw [if_pos h]
    simp_rw [if_pos (h _)]
    exact mul_comm _ _
  · rw [if_neg h]
    push Not at h
    obtain ⟨v,hv⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (if_neg hv),mul_zero,mul_zero]

theorem color_expansion (I : V → Type) [∀ v, Fintype (I v)] (a : V → ℝ)
    {g : ℝ} (hg : 0 < g) :
    ∃ (J : Type) (_ : Fintype J) (P : J → Wiring I) (w : J → ℝ),
      (∀ j, valid (P j)) ∧ (∀ j, 0 ≤ w j) ∧
      ∀ (X : Type) [Fintype X] (c : X → Label I) (F : X → ℝ),
        (∑ x, F x * ∏ v, vertex (a v) g (c x v)) =
          ∑ j, w j * ∑ x, if agrees (P j) (c x) then F x else 0 := by
  choose J hJ P w he hw hc using fun v => vertex_partitions (I v) (a v) hg
  let _ : ∀ v, Fintype (J v) := hJ
  refine ⟨∀ v, J v, inferInstance, fun j v => P v (j v), fun j => ∏ v, w v (j v),
    fun j v => he v (j v), fun j => Finset.prod_nonneg fun v _ => hw v (j v),?_⟩
  intro X hX c F
  simp_rw [hc]
  exact expand w (fun v j x => compatible (P v j) (c x v)) F

theorem current_expansion (I : V → Type) [∀ v, Fintype (I v)] (a : V → ℝ)
    {g : ℝ} (hg : 0 < g) :
    ∃ (J : Type) (_ : Fintype J) (P : J → Wiring I) (w : J → ℝ),
      (∀ j, valid (P j)) ∧ (∀ j, 0 ≤ w j) ∧
      ∀ (X : Type) [Fintype X] (c : X → Label I) (F : X → ℝ),
        (∑ x, F x * ∏ v, doubleMoment (a v) g (c x v)) =
          ∑ j, w j * ∑ x, if admissible (P j) (c x) then F x else 0 := by
  choose J hJ P w he hw hc using fun v => local_switching (I v) (a v) hg
  let _ : ∀ v, Fintype (J v) := hJ
  refine ⟨∀ v, J v, inferInstance, fun j v => P v (j v), fun j => ∏ v, w v (j v),
    fun j v => he v (j v), fun j => Finset.prod_nonneg fun v _ => hw v (j v),?_⟩
  intro X hX c F
  simp_rw [hc]
  exact expand w (fun v j x => allows (P v j) (c x v)) F

section Switch
variable [AddCommGroup X]

def possible (A : Label I → Prop) (c : X →+ Label I) (b : Label I) :=
  ∃ x, A (c x + b)

def count (A : Label I → Prop) (c : X →+ Label I) : ℝ := ∑ x, if A (c x) then 1 else 0

omit [Fintype V] [Fintype X] [∀ v, Fintype (I v)] in
lemma shift_iff {A : Label I → Prop} (ha : ∀ {u v}, A u → A v → A (u+v))
    (c : X →+ Label I) (b : Label I) {z : X} (hz : A (c z + b)) (x : X) :
    A (c (x+z) + b) ↔ A (c x) := by
  rw [map_add, add_assoc]
  refine ⟨fun h => ?_,fun h => ha h hz⟩
  have he := ha h hz
  rwa [add_assoc,label_twice,add_zero] at he

omit [Fintype V] [∀ v, Fintype (I v)] in
lemma shift_count {A : Label I → Prop} (ha : ∀ {u v}, A u → A v → A (u+v))
    (c : X →+ Label I) (b : Label I) :
    (∑ x, if A (c x + b) then (1:ℝ) else 0) =
      if possible A c b then count A c else 0 := by
  by_cases h : possible A c b
  · rw [if_pos h]
    obtain ⟨z,hz⟩ := h
    symm
    exact Fintype.sum_equiv (Equiv.addRight z) _ _ fun x => by
      simp only [Equiv.coe_addRight,shift_iff ha c b hz]
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun x _ => if_neg fun hx => h ⟨x,hx⟩

/-- For fixed multiplicities the weight of a split of the sources is the
weight with all sources in the first copy, restricted to the wirings in
which the second sources can be joined by switching edge labels. -/
theorem finite_switching (a : V → ℝ) {g : ℝ} (hg : 0 < g) (c : X →+ Label I) :
    ∃ (J : Type) (_ : Fintype J) (P : J → Wiring I) (w : J → ℝ),
      (∀ j, valid (P j)) ∧ (∀ j, 0 ≤ w j) ∧
      ∀ b : Label I, (∑ x, ∏ v, doubleMoment (a v) g ((c x + b) v)) =
        ∑ j, if possible (admissible (P j)) c b then w j else 0 := by
  obtain ⟨J,hJ,P,w,he,hw,hc⟩ := current_expansion I a hg
  refine ⟨J,hJ,P,fun j => w j * count (admissible (P j)) c,he,
    fun j => mul_nonneg (hw _) (Finset.sum_nonneg fun _ _ => by split <;> norm_num),fun b => ?_⟩
  have ht := hc X (fun x => c x + b) (fun _ => 1)
  simp only [one_mul] at ht
  refine ht.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [shift_count (A := admissible (P j)) (fun h h' => h.add h') c b, mul_ite,mul_zero]

end Switch
end
end ConformalQFT.Lattice.Uniqueness.Tangle
