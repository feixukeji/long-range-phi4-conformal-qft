import ConformalQFT.SpinUniquenessMarked

/-! From sums over all marked occurrences to factorial moments. The
diagonals cost at most the number of repeated tuples. -/

namespace ConformalQFT.Lattice.Uniqueness.Tangle
open MeasureTheory Set Filter Topology
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
variable {Y Z V : Type} [Fintype Y] [Fintype Z]

def select (D : Bond V → Prop) (e : Y → Bond V) := Finset.univ.filter fun i => D (e i)

def falling (n k : ℕ) : ℝ := n.descFactorial k

lemma falling_one (n : ℕ) : falling n 1 = n := by simp [falling]

lemma falling_two (n : ℕ) : falling n 2 = (n:ℝ)^2 - n := by
  cases n <;> simp [falling,Nat.descFactorial]
  ring

lemma falling_three (n : ℕ) : falling n 3 = (n:ℝ)^3 - 3*(n:ℝ)^2 + 2*n := by
  match n with
  | 0 | 1 | .succ (.succ n) => simp [falling,Nat.descFactorial] <;> ring

lemma falling_four (n : ℕ) :
    falling n 4 + 6 * falling n 3 + 7 * falling n 2 + falling n 1 = (n:ℝ)^4 := by
  rw [falling_one,falling_two,falling_three]
  match n with
  | 0 | 1 | 2 | .succ (.succ (.succ n)) => simp [falling,Nat.descFactorial] <;> ring

lemma marked_select (D : Bond V → Prop) (e : Y → Bond V) (b d : Z → Bit)
    (P : Wiring (Ends e)) :
    marked D b d e P = ∑ l : Z ↪ ↥(select D e),
      score P (lift (l.trans (Function.Embedding.subtype _)) b)
        (lift (l.trans (Function.Embedding.subtype _)) d) := by
  let S := select D e
  let h (l : Z ↪ Y) := ∀ z, l z ∈ S
  have he (l : Z ↪ Y) : (∏ z, ind (D (e (l z)))) = ind (h l) := by
    by_cases hl : h l
    · rw [ind_of hl]
      exact Finset.prod_eq_one fun z _ => ind_of (Finset.mem_filter.mp (hl z)).2
    rw [ind_not hl]
    unfold h at hl
    push Not at hl
    obtain ⟨z,hz⟩ := hl
    exact Finset.prod_eq_zero (Finset.mem_univ z) (ind_not fun he =>
      hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))
  unfold marked
  trans ∑ l ∈ Finset.univ.filter h, score P (lift l b) (lift l d)
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [he]
    by_cases hl : h l
    · rw [ind_of hl,one_mul,if_pos hl]
    · rw [ind_not hl,zero_mul,if_neg hl]
  symm
  let g : S ↪ Y := Function.Embedding.subtype _
  refine Finset.sum_bij (fun l _ => l.trans g) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun z => (l z).property⟩
  · exact fun _ _ _ _ hh => Function.Embedding.ext fun z =>
      g.injective (DFunLike.congr_fun hh z)
  · intro l hl
    let r : Z ↪ S := ⟨fun z => ⟨l z, (Finset.mem_filter.mp hl).2 z⟩,
      fun _ _ he => l.injective (congrArg Subtype.val he)⟩
    exact ⟨r, Finset.mem_univ _,Function.Embedding.ext fun _ => rfl⟩

lemma marked_zero (D : Bond V → Prop) (e : Y → Bond V) (k : ℕ) (P : Wiring (Ends e)) :
    marked D (0 : Fin k → Bit) 0 e P = falling (select D e).card k := by
  rw [marked_select]
  simp only [lift_zero,score_zero,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
    Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_coe,falling]

omit [Fintype Y] [Fintype Z] in
lemma lift_add (l : Z ↪ Y) (b d : Z → Bit) : lift l (b+d) = lift l b + lift l d := by
  funext i
  by_cases hi : i ∈ range l
  · obtain ⟨z,rfl⟩ := hi
    simp
  simp only [Pi.add_apply,lift_other _ _ hi,add_zero]

omit [Fintype Y] [Fintype Z] in
lemma lift_mark [DecidableEq Y] [DecidableEq Z] (l : Z ↪ Y) (z : Z) :
    lift l (mark z) = mark (l z) := by
  funext i
  by_cases hi : i ∈ range l
  · obtain ⟨x,rfl⟩ := hi
    rw [lift_self]
    simp [mark,Pi.single_apply]
  rw [lift_other _ _ hi]
  simp [mark,show i ≠ l z from fun h => hi ⟨z,h.symm⟩]

variable [DecidableEq Y]

omit [Fintype Y] in
private lemma repeats (S : Finset Y) (m : ℕ) (F : (Fin m → Y) → ℝ)
    (hb : ∀ l, |F l| ≤ 1) :
    |(∑ l : Fin m → S, F (fun i => (l i).val)) -
        ∑ l : Fin m ↪ S, F (fun i => (l i).val)| ≤
      (S.card:ℝ)^m - falling S.card m := by
  let T := (Finset.univ : Finset (Fin m ↪ S)).image DFunLike.coe
  have hi : Function.Injective (DFunLike.coe : (Fin m ↪ S) → Fin m → S) := DFunLike.coe_injective
  let f (l : Fin m → S) := F (fun i => (l i).val)
  have he : (∑ l : Fin m ↪ S, F (fun i => (l i).val)) = ∑ l ∈ T, f l := by
    unfold T
    rw [Finset.sum_image hi.injOn]
  rw [he,← Finset.sum_sdiff (Finset.subset_univ T) (f := f),add_sub_cancel_right]
  have hh (l) : |f l| ≤ 1 := hb _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ => hh l).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Nat.cast_sub (Finset.card_le_card (Finset.subset_univ T))]
  simp [T, Finset.card_image_of_injective _ hi,falling]

lemma marked_compare (D : Bond V → Prop) (e : Y → Bond V) (P : Wiring (Ends e))
    {m : ℕ} (b d : Fin m → Bit) (u v : (Fin m → Y) → Y → Bit)
    (hu : ∀ l : Fin m ↪ Y, lift l b = u l) (hv : ∀ l : Fin m ↪ Y, lift l d = v l) :
    |(∑ l : Fin m → ↥(select D e),
      score P (u fun i => (l i).val) (v fun i => (l i).val)) - marked D b d e P| ≤
      ((select D e).card : ℝ)^m - falling (select D e).card m := by
  rw [marked_select]
  simp_rw [hu,hv]
  exact repeats _ _ (fun l => score P (u l) (v l)) (fun _ => score_abs ..)

omit [Fintype Y] [DecidableEq Y] in
lemma one_eq (S : Finset Y) (F : Y → ℝ) :
    (∑ l : Fin 1 → S, F (l 0).val) = ∑ i ∈ S, F i := by
  rw [← Finset.sum_coe_sort S]
  exact (Equiv.funUnique (Fin 1) S).sum_comp (fun i => F i.val)

omit [Fintype Y] [DecidableEq Y] in
lemma two_eq (S : Finset Y) (F : Y → Y → ℝ) :
    (∑ l : Fin 2 → S, F (l 0).val (l 1).val) = ∑ i ∈ S, ∑ j ∈ S, F i j := by
  rw [← (Fin.consEquiv (fun _ : Fin 2 => S)).sum_comp,Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply,Fin.cons_zero,show (1:Fin 2) = Fin.succ 0 from rfl,Fin.cons_succ]
  rw [← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl fun i _ => one_eq S (F i.val)

omit [Fintype Y] [DecidableEq Y] in
lemma three_eq (S : Finset Y) (F : Y → Y → Y → ℝ) :
    (∑ l : Fin 3 → S, F (l 0).val (l 1).val (l 2).val) =
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, F i j k := by
  rw [← (Fin.consEquiv (fun _ : Fin 3 => S)).sum_comp,Fintype.sum_prod_type]
  rw [← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl fun i _ => two_eq S (F i.val)

lemma marked_one (D : Bond V → Prop) (e : Y → Bond V) (P : Wiring (Ends e)) :
    marked D (mark (0:Fin 1)) 0 e P = bridges P (select D e) := by
  have h := marked_compare D e P (mark (0:Fin 1)) 0 (fun l => mark (l 0)) (fun _ => 0)
    (fun l => lift_mark l _) lift_zero
  rw [pow_one,falling_one,sub_self,abs_nonpos_iff,sub_eq_zero] at h
  exact h.symm.trans (one_eq _ (fun i => score P (mark i) 0))

lemma marked_energy (D : Bond V → Prop) (e : Y → Bond V) (P : Wiring (Ends e)) :
    |energy2 P (select D e) - marked D (mark (0:Fin 2) + mark 1) 0 e P| ≤ (select D e).card := by
  have h := marked_compare D e P (mark (0:Fin 2) + mark 1) 0
    (fun l => mark (l 0) + mark (l 1)) (fun _ => 0)
    (fun l => by rw [lift_add,lift_mark,lift_mark]) lift_zero
  rw [two_eq _ (fun i j => score P (mark i + mark j) 0),falling_two,sub_sub_cancel] at h
  exact h

lemma marked_overlap (D : Bond V → Prop) (e : Y → Bond V) (P : Wiring (Ends e)) :
    |overlap2 P (select D e) - marked D 0 (mark (0:Fin 2) + mark 1) e P| ≤ (select D e).card := by
  have h := marked_compare D e P 0 (mark (0:Fin 2) + mark 1)
    (fun _ => 0) (fun l => mark (l 0) + mark (l 1))
    lift_zero (fun l => by rw [lift_add,lift_mark,lift_mark])
  rw [two_eq _ (fun i j => score P 0 (mark i + mark j)),falling_two,sub_sub_cancel] at h
  exact h

lemma marked_mixed (D : Bond V → Prop) (e : Y → Bond V) (P : Wiring (Ends e)) :
    |mixed3 P (select D e) - marked D (mark (0:Fin 3)) (mark 1 + mark 2) e P| ≤
      3 * ((select D e).card:ℝ)^2 := by
  have h := marked_compare D e P (mark (0:Fin 3)) (mark 1 + mark 2)
    (fun l => mark (l 0)) (fun l => mark (l 1) + mark (l 2))
    (fun l => lift_mark l _) (fun l => by rw [lift_add,lift_mark,lift_mark])
  rw [three_eq _ (fun i j k => score P (mark i) (mark j + mark k)),falling_three] at h
  exact h.trans (by linarith [Nat.cast_nonneg (α := ℝ) (select D e).card])

end
end ConformalQFT.Lattice.Uniqueness.Tangle
