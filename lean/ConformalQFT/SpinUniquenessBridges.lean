import ConformalQFT.SpinUniquenessCuts

/-! Three internal bridges are ordered by their cuts unless the block
can see independent terminal colorings. This is a finite graph argument. -/

namespace ConformalQFT.Lattice.Uniqueness.Tangle
open MeasureTheory Set Filter Topology
noncomputable section
open scoped Classical
set_option maxHeartbeats 1300000
variable {V Y : Type} {e : Y → Bond V} {P : Wiring (Ends e)} {B : Set V}
  [Fintype Y] [DecidableEq Y] {i j k : Y}

def links (P : Wiring (Ends e)) (i j : Y) :=
  closed P (coloring e) (parity (mark i + mark j))

def between (P : Wiring (Ends e)) (i j k : Y) :=
  separates P (coloring e) (twist e (mark i)) (parity (mark j + mark k))

lemma pair_parity (i j : Y) (u : Y → Bit) :
    parity (mark i + mark j) u = u i + u j := by
  change (∑ y, (mark i y + mark j y) * u y) = _
  simp [mark,add_mul,Finset.sum_add_distrib,Pi.single_apply,ite_mul]

lemma between_iff : between P i j k ↔ links P j k ∧ ∃ u, cut P i u ∧ u j + u k = 1 := by
  simp only [between,separates,links,cut,pair_parity]

lemma between_bridge (h : between P i j k) : bridge P i :=
  let ⟨_,u,hu,_⟩ := between_iff.mp h
  ⟨u,hu⟩

variable [Fintype V] [DecidableEq V]

lemma align (h : valid P) (hf : ¬fork P B) (hi : inside e B i) (hj : inside e B j)
    {u : Y → Bit} (hu : cut P i u) (hb : bridge P j) :
    ∃ v, cut P j v ∧ ∀ y ∈ terminals e, u y = v y := by
  obtain ⟨w,hw⟩ := hb
  have he : ∃ z ∈ wire P univ, ∀ y ∈ terminals e, (u+w) y = z y := by
    by_contra hn
    exact hf ⟨u,cut_free hi hu,w,cut_free hj hw,cut_odd h hi hu,cut_odd h hj hw,hn⟩
  obtain ⟨z,hz,hz'⟩ := he
  refine ⟨w+z, cut_add hw hz,fun y hy => ?_⟩
  rw [Pi.add_apply,← hz' y hy,Pi.add_apply,add_left_comm,bit_twice,add_zero]

lemma linked (h : valid P) (hf : ¬fork P B) (hi : inside e B i) (hj : inside e B j)
    (ha : bridge P i) (hb : bridge P j) : links P i j := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv,he⟩ := align h hf hi hj hu hb
  intro z hz
  have hm := (mem_full _).mpr hz
  have ht : z i = z j := by
    rw [cut_test h hi hu z hm,cut_test h hj hv z hm]
    exact Finset.sum_congr rfl fun y hy => by rw [he y hy]
  rw [pair_parity, ht,bit_twice]

lemma ordered_pair (h : valid P) (hi : inside e B i) (hj : inside e B j) (hne : i ≠ j)
    {u v : Y → Bit} (hu : cut P i u) (hv : cut P j v) (he : ∀ y ∈ terminals e, u y = v y) :
    v i + u j = 1 := by
  have hm : ∀ x : Bit, x*x = x := by decide
  rw [cut_cross h hi hj hne hu hv, ← cut_odd h hi hu]
  exact Finset.sum_congr rfl fun y hy => by rw [← he y hy,hm]

private lemma tournament (a b c d e f : Bit) (h1 : a+b=1) (h2 : c+d=1) (h3 : e+f=1) :
    b+d=1 ∨ a+f=1 ∨ c+e=1 := by
  revert a b c d e f
  decide

theorem three_bridges (h : valid P) (hi : inside e B i) (hj : inside e B j)
    (hk : inside e B k) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ha : bridge P i) (hb : bridge P j) (hc : bridge P k) :
    fork P B ∨ between P i j k ∨ between P j i k ∨ between P k i j := by
  by_cases hf : fork P B
  · exact Or.inl hf
  right
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv,he⟩ := align h hf hi hj hu hb
  obtain ⟨w,hw,he'⟩ := align h hf hi hk hu hc
  have he'' (y) (hy : y ∈ terminals e) := (he y hy).symm.trans (he' y hy)
  rcases tournament _ _ _ _ _ _ (ordered_pair h hi hj hij hu hv he)
    (ordered_pair h hi hk hik hu hw he') (ordered_pair h hj hk hjk hv hw he'') with ht|ht|ht
  · exact Or.inl (between_iff.mpr ⟨linked h hf hj hk hb hc,u,hu,ht⟩)
  · exact Or.inr (Or.inl (between_iff.mpr ⟨linked h hf hi hk ⟨u,hu⟩ hc,v,hv,ht⟩))
  · exact Or.inr (Or.inr (between_iff.mpr ⟨linked h hf hi hj ⟨u,hu⟩ hb,w,hw,ht⟩))

def collapsed (P : Wiring (Ends e)) (B : Set V) (i : Y) :=
  ∀ u ∈ wire P B, ∀ v ∈ B, ∀ p : Ends e v, u p.val.1 = u i

omit [DecidableEq Y] in
theorem forks_le_terminals {D : Type} [Fintype D]
    (h : valid P) (A : D → Set V) (dis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hf : ∀ i, fork P (A i)) (hc : ∀ i, ∃ y, collapsed P (A i) y) :
    Fintype.card D ≤ (terminals e).card := by
  choose c hc using hc
  refine branch_bound _ (wire P univ) (fun i => wire P (A i)ᶜ) c
    (fun i => wire_sub _ _) (wire_even h) ?_ hf
  intro i j hij u hu v hv x _ p q hpq
  change (u p.val.1 - u (c j)) * (v p.val.1 - v (c i)) =
    (u q.val.1 - u (c j)) * (v q.val.1 - v (c i))
  have hu' : u ∈ wire P (A j) := fun y hy => hu y (fun ht => Set.disjoint_left.mp (dis hij) ht hy)
  have hv' : v ∈ wire P (A i) := fun y hy => hv y (fun ht => Set.disjoint_left.mp (dis hij) hy ht)
  by_cases hx : x ∈ A i
  · rw [hc i v hv' _ hx p,hc i v hv' _ hx q,sub_self,mul_zero,mul_zero]
  by_cases hy : x ∈ A j
  · rw [hc j u hu' _ hy p,hc j u hu' _ hy q,sub_self,zero_mul,zero_mul]
  have ha : u p.val.1 = u q.val.1 := hu x hx p q hpq
  have hb : v p.val.1 = v q.val.1 := hv x hy p q hpq
  rw [ha,hb]

end
end ConformalQFT.Lattice.Uniqueness.Tangle
