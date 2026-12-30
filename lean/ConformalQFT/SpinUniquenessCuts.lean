import ConformalQFT.SpinUniquenessArms

/-! Parity on the external edges detects which side of a bridge a
second edge lies on. The formulas count a loop twice at its vertex. -/

namespace ConformalQFT.Lattice.Uniqueness.Tangle
open MeasureTheory Set Filter Topology
noncomputable section
open scoped Classical
set_option maxHeartbeats 1500000
variable {V Y : Type}

def terminals [Fintype Y] (e : Y → Bond V) := Finset.univ.filter fun i => (e i).2 = none

def wire {e : Y → Bond V} (P : Wiring (Ends e)) (S : Set V) : Subring (Y → Bit) where
  carrier := {u | ∀ v ∈ S, compatible (P v) (coloring e u v)}
  add_mem' := fun ha hb v hv => compatible_add (P v) (ha v hv) (hb v hv)
  zero_mem' := fun _ _ _ _ _ => rfl
  neg_mem' := by
    intro u hu v hv i j h
    exact congrArg Neg.neg (hu v hv i j h)
  one_mem' := fun _ _ _ _ _ => rfl
  mul_mem' := fun ha hb v hv i j h => congrArg₂ (· * ·) (ha v hv i j h) (hb v hv i j h)

def mark [DecidableEq Y] (y : Y) : Y → Bit := Pi.single y 1

def cut [DecidableEq Y] {e : Y → Bond V} (P : Wiring (Ends e)) (i : Y) (u : Y → Bit) :=
  agrees P (coloring e u + twist e (mark i))

def bridge [DecidableEq Y] {e : Y → Bond V} (P : Wiring (Ends e)) (i : Y) := ∃ u, cut P i u

def inside (e : Y → Bond V) (B : Set V) (i : Y) :=
  (e i).1 ∈ B ∧ ∃ v ∈ B, (e i).2 = some v

def fork [Fintype Y] {e : Y → Bond V} (P : Wiring (Ends e)) (B : Set V) :=
  branch (terminals e) (wire P univ) (wire P Bᶜ)

variable {e : Y → Bond V} {P : Wiring (Ends e)} {B : Set V} {i j k : Y}

lemma mem_wire (u : Y → Bit) (S : Set V) :
    u ∈ wire P S ↔ ∀ v ∈ S, compatible (P v) (coloring e u v) := Iff.rfl

lemma mem_full (u : Y → Bit) : u ∈ wire P univ ↔ agrees P (coloring e u) :=
  ⟨fun h v => h v (mem_univ _),fun h v _ => h v⟩

lemma wire_sub (P : Wiring (Ends e)) (S : Set V) : wire P univ ≤ wire P S :=
  fun _ h v _ => h v (mem_univ _)

variable [DecidableEq Y]
lemma cut_free {u : Y → Bit} (hi : inside e B i) (hu : cut P i u) : u ∈ wire P Bᶜ := by
  intro v hv
  have ht : twist e (mark i) v = 0 := by
    ext p
    by_cases h : p.val.1 = i
    · have hx := p.property
      rw [endMap,endAt,h] at hx
      obtain ⟨h1,w,hw,h2⟩ := hi
      split at hx
      · exact (hv (Option.some.inj hx ▸ h1)).elim
      · rw [h2] at hx
        exact (hv (Option.some.inj hx ▸ hw)).elim
    · simp [twist,mark,h]
  simpa only [Pi.add_apply,ht,add_zero] using hu v

lemma cut_add {u z : Y → Bit} (hu : cut P i u) (hz : z ∈ wire P univ) : cut P i (u+z) := by
  unfold cut
  rw [map_add,add_right_comm]
  exact agrees.add hu ((mem_full _).mp hz)

lemma compatible_mul {ι : Type} (Q : Setoid ι) {u v : ι → Bit}
    (hu : compatible Q u) (hv : compatible Q v) : compatible Q (u*v) :=
  fun i j h => congrArg₂ (· * ·) (hu i j h) (hv i j h)

lemma even_sum {ι : Type} [Fintype ι] (Q : Setoid ι) (h : evenBlocks Q)
    {u : ι → Bit} (hu : compatible Q u) : ∑ i, u i = 0 := by
  let q := Quotient.mk Q
  let _ : Fintype (Quotient Q) := Fintype.ofSurjective q (Quotient.mk_surjective)
  rw [← Finset.sum_fiberwise Finset.univ q u]
  refine Finset.sum_eq_zero fun y _ => ?_
  obtain ⟨j,rfl⟩ := Quotient.mk_surjective y
  have he (i) : q i = Quotient.mk Q j ↔ Q.r j i :=
    eq_comm.trans Quotient.eq
  simp_rw [he]
  rw [Finset.sum_congr rfl (fun i hi => (hu j i (Finset.mem_filter.mp hi).2).symm),
    Finset.sum_const,nsmul_eq_mul,ZMod.natCast_eq_zero_iff_even.mpr (h j),zero_mul]

variable [Fintype V] [Fintype Y] [DecidableEq V]
omit [DecidableEq Y] in
lemma port_sum (h : valid P) (f : Y × Bit → Bit)
    (hf : ∀ v, compatible (P v) (fun p : Ends e v => f p.val)) :
    (∑ i, (f (i,0) + f (i,1))) = ∑ i ∈ terminals e, f (i,1) := by
  have ht (v : V) : ∑ p : Ends e v, f p.val = 0 := even_sum _ (h v) (hf v)
  have he (p : Y × Bit) : endMap e p = none ↔ p.2 = 1 ∧ (e p.1).2 = none := by
    rcases bit_cases p.2 with hp|hp <;> simp [endMap,endAt,hp]
  have hg : (∑ p, f p) = ∑ p ∈ Finset.univ.filter (fun p => endMap e p = none), f p := by
    rw [← Fintype.sum_fiberwise (endMap e) f,Fintype.sum_option]
    simp_rw [ht,Finset.sum_const_zero,add_zero]
    exact Finset.sum_subtype _ (by simp) _ |>.symm
  rw [Fintype.sum_prod_type,Finset.sum_filter,Fintype.sum_prod_type] at hg
  have hbit : (Finset.univ : Finset Bit) = {0,1} := by decide
  simp only [hbit, Finset.sum_insert (by simp : (0:Bit) ∉ ({1}:Finset Bit)),Finset.sum_singleton,
    he,zero_ne_one,false_and,true_and,if_false,zero_add] at hg
  rw [terminals,Finset.sum_filter]
  exact hg

omit [DecidableEq Y] in
lemma wire_even (h : valid P) (u : Y → Bit) (hu : u ∈ wire P univ) :
    oddAt (terminals e) u = 0 := by
  have ht := port_sum h (fun p => u p.1) ((mem_full _).mp hu)
  simpa only [bit_twice,Finset.sum_const_zero,oddAt] using ht.symm

def sideColor (i : Y) (u : Y → Bit) (p : Y × Bit) := u p.1 + p.2 * mark i p.1

omit [Fintype V] [DecidableEq V] in
lemma on_terminals {i : Y} (hi : inside e B i) (u : Y → Bit) (y : Y) (hy : y ∈ terminals e) :
    sideColor i u (y,1) = u y := by
  have hn : y ≠ i := by
    rintro rfl
    obtain ⟨_,v,_,hv⟩ := hi
    exact (by simp [hv] : (e y).2 ≠ none) (Finset.mem_filter.mp hy).2
  simp [sideColor,mark,hn]

lemma cut_test (h : valid P) (hi : inside e B i) {u : Y → Bit} (hu : cut P i u)
    (z : Y → Bit) (hz : z ∈ wire P univ) :
    z i = ∑ y ∈ terminals e, u y * z y := by
  have ht := port_sum h (fun p => sideColor i u p * z p.1)
    (fun v => compatible_mul _ (hu v) ((mem_full _).mp hz v))
  refine Eq.trans ?_ (ht.trans (Finset.sum_congr rfl fun y hy => by rw [on_terminals hi _ y hy]))
  have he (y : Y) : sideColor i u (y,0) * z y + sideColor i u (y,1) * z y =
      if y = i then z y else 0 := by
    simp only [sideColor,zero_mul,one_mul,add_zero,← add_mul,← add_assoc,bit_twice,zero_add]
    simp [mark,Pi.single_apply,ite_mul]
  simp only [he,Finset.sum_ite_eq',Finset.mem_univ,if_true]

lemma cut_odd (h : valid P) (hi : inside e B i) {u : Y → Bit} (hu : cut P i u) :
    oddAt (terminals e) u = 1 := by
  simpa only [oddAt,Pi.one_apply,mul_one] using (cut_test h hi hu 1 (one_mem _)).symm

lemma cut_cross (h : valid P) (hi : inside e B i) (hj : inside e B j) (hne : i ≠ j)
    {u v : Y → Bit} (hu : cut P i u) (hv : cut P j v) :
    v i + u j = ∑ y ∈ terminals e, u y * v y := by
  have ht := port_sum h (fun p => sideColor i u p * sideColor j v p)
    (fun x => compatible_mul _ (hu x) (hv x))
  refine Eq.trans ?_ (ht.trans (Finset.sum_congr rfl fun y hy => by
    rw [on_terminals hi _ y hy,on_terminals hj _ y hy]))
  have he (y : Y) : sideColor i u (y,0) * sideColor j v (y,0) +
      sideColor i u (y,1) * sideColor j v (y,1) =
      (if y = i then v y else 0) + (if y = j then u y else 0) := by
    have hx : mark i y * mark j y = 0 := by
      by_cases hy : y = i
      · simp [mark,hy,hne]
      · simp [mark,Pi.single_apply,hy]
    simp only [sideColor,zero_mul,one_mul,add_zero,mul_add,add_mul,hx]
    have ha := bit_twice (u y * v y)
    have h1 : mark i y * v y = if y = i then v y else 0 := by simp [mark,Pi.single_apply,ite_mul]
    have h2 : u y * mark j y = if y = j then u y else 0 := by simp [mark,Pi.single_apply,mul_ite]
    rw [← h1,← h2]
    linear_combination (norm := ring) ha
  simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]

end
end ConformalQFT.Lattice.Uniqueness.Tangle
