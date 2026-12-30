import ConformalQFT.SpinUniquenessSlots

/-! Two copies of a finite star force a joint component, without changing
degree parity. The number of choices of inserted slots is bounded whenever
the number of incident edges is bounded. -/

namespace ConformalQFT.Lattice.Uniqueness.Tangle
open MeasureTheory Set Filter Topology
noncomputable section
open scoped Classical
set_option maxHeartbeats 1500000
variable {V Z : Type} {k n M : ℕ} [Fintype Z] {B : Set V} {x : V} {y : Z → V}

def star (x : V) (y : Z → V) (p : Z × Bit) : Bond V := (x,some (y p.1))

lemma star_strength (κ : Bond V → ℝ) (x : V) (y : Z → V) :
    (∏ z, κ (star x y z)) = ∏ j, κ (x,some (y j)) ^ 2 := by
  rw [Fintype.prod_prod_type]
  simp [star,Bit,ZMod.card]

variable {h : Fintype.card (Z × Bit) = k} {l : Z × Bit ↪ Fin (n+k)}
  {e : Fin n → Bond V}

omit [Fintype Z] in
lemma star_inside (hx : x ∈ B) (hy : ∀ z, y z ∈ B) (p : Z × Bit) :
    (star x y p).1 ∈ B ∧ ∃ v ∈ B, (star x y p).2 = some v :=
  ⟨hx,_,hy p.1,rfl⟩

lemma fill_inside (hx : x ∈ B) (hy : ∀ z, y z ∈ B) {i : Fin (n+k)}
    (hi : i ∉ range (freeSlots h l)) :
    inside (fill h l (star x y) e) B i := by
  obtain ⟨p,rfl⟩ := (slots_cover h l i).resolve_right hi
  unfold inside
  rw [fill_left]
  exact star_inside hx hy p

lemma star_collapse [Nonempty Z] (h : Fintype.card (Z × Bit) = k)
    (l : Z × Bit ↪ Fin (n+k)) (e : Fin n → Bond V) (hx : x ∈ B)
    (hy : ∀ v ∈ B, v = x ∨ ∃ z, y z = v)
    (Q : Wiring (Ends (fill h l (star x y) e))) (hq : ∀ v ∈ B, Q v = ⊤) :
    ∃ i, collapsed Q B i := by
  obtain ⟨z⟩ := ‹Nonempty Z›
  let f := fill h l (star x y) e
  let L (w : Z) : Ends f x := ⟨(l (w,0),0),by simp [endMap,endAt,f,star]⟩
  let R (w : Z) : Ends f (y w) := ⟨(l (w,0),1),by simp [endMap,endAt,f,star]⟩
  refine ⟨l (z,0),fun u hu v hv p => ?_⟩
  have he (v : V) (hv : v ∈ B) (p q : Ends f v) : u p.val.1 = u q.val.1 :=
    hu v hv p q (by rw [hq v hv]; trivial)
  rcases hy v hv with rfl|⟨w,rfl⟩
  · exact he _ hx p (L z)
  exact (he _ hv p (R w)).trans (he _ hx (L w) (L z))

lemma fill_incident (h : Fintype.card Z = k) (l : Z ↪ Fin (n+k))
    (w : Z → Bond V) (e : Fin n → Bond V) (B : Set V) :
    (incident B (fill h l w e)).card ≤ k + (incident B e).card := by
  have hsub : incident B (fill h l w e) ⊆
      Finset.univ.map l ∪ (incident B e).map (freeSlots h l) := by
    intro i hi
    rcases slots_cover h l i with ⟨z,rfl⟩|⟨z,rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_map_of_mem _ (Finset.mem_univ _))
    refine Finset.mem_union_right _ (Finset.mem_map_of_mem _ ?_)
    simpa [incident] using hi
  simpa [h] using (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

variable [DecidableEq V]

lemma degree_formula {Y : Type} [Fintype Y] (v : V) (e : Y → Bond V) :
    Fintype.card (Ends e v) =
      ∑ i, ∑ d, if endAt (e i) d = some v then 1 else 0 := by
  rw [← Fintype.sum_prod_type' (fun i d => if endAt (e i) d = some v then 1 else (0:ℕ))]
  rw [Fintype.card_subtype,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rfl

lemma star_even (h : Fintype.card (Z × Bit) = k) (l : Z × Bit ↪ Fin (n+k))
    (e : Fin n → Bond V) (x : V) (y : Z → V) (v : V) (he : Even (Fintype.card (Ends e v))) :
    Even (Fintype.card (Ends (fill h l (star x y) e) v)) := by
  rw [degree_formula] at he ⊢
  rw [← (slots h l).sum_comp, Fintype.sum_sum_type]
  simp only [fill,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
  refine Even.add ?_ he
  rw [Fintype.sum_prod_type]
  let F (z : Z) := ∑ d, if endAt (x,some (y z)) d = some v then 1 else (0:ℕ)
  change Even (∑ z, ∑ _ : Bit, F z)
  simp only [Finset.sum_const,Finset.card_univ,show Fintype.card Bit = 2 from ZMod.card _,
    nsmul_eq_mul,← Finset.mul_sum]
  exact even_two_mul (∑ z, F z)

lemma matching_count (w : Z → Bond V) (hw : ∀ z, touches B (w z))
    {Y : Type} [Fintype Y] (f : Y → Bond V) (hm : (incident B f).card ≤ M) :
    (Finset.univ.filter (fun l : Z ↪ Y => f ∘ l = w)).card ≤ M ^ Fintype.card Z := by
  let T := Finset.univ.filter (fun l : Z ↪ Y => f ∘ l = w)
  let F (l : T) (z : Z) : ↥(incident B f) := ⟨l.val z, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,by
      have he : f (l.val z) = w z := congrFun (Finset.mem_filter.mp l.property).2 z
      rw [he]; exact hw _⟩⟩
  have hi : Function.Injective F := fun i j h => Subtype.ext (Function.Embedding.ext
    fun z => congrArg Subtype.val (congrFun h z))
  have hc := Fintype.card_le_of_injective F hi
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_coe] at hc
  exact hc.trans (Nat.pow_le_pow_left hm _)

lemma matching_sum (h : Fintype.card Z = k) (w : Z → Bond V)
    (hw : ∀ z, touches B (w z)) {Y : Type} [Fintype Y] (f : Y → Bond V)
    (M : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∑ l : Z ↪ Y, if f ∘ l = w then (if (incident B f).card ≤ M then t else 0) else 0)
      ≤ (M:ℝ)^k * t := by
  by_cases hm : (incident B f).card ≤ M
  · simp only [if_pos hm,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ ht
    have hi := matching_count w hw f hm
    rw [h] at hi
    exact_mod_cast hi
  simp only [if_neg hm,ite_self,Finset.sum_const_zero]
  exact mul_nonneg (by positivity) ht

end
end ConformalQFT.Lattice.Uniqueness.Tangle
