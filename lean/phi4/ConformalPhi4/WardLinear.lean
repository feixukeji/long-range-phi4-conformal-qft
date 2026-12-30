import ConformalPhi4.InsAnchor

/-! §9.2 的代数部分。锚块上的权置零后，每个非零的团至多选中一个插入。
分别在涨落、抽取与边界修正三处传递线性组合。 -/

open Finset

namespace ConformalPhi4.Ins

open Polymer Cluster Extraction Reblock Step Classical

variable {ι R : Type*} [CommRing R]

/-- 有锚块时线性组合，无锚块时三个值是同一个体权。 -/
def Comb (p : Prop) (a b x u v : R) : Prop :=
  (p → x = a * u + b * v) ∧ (¬ p → x = u ∧ x = v)

namespace Comb

variable {p : Prop} {a b x u v : R}

lemma zero : Comb p a b 0 0 0 := by simp [Comb]

lemma mul_left (h : Comb p a b x u v) (t : R) : Comb p a b (t*x) (t*u) (t*v) := by
  refine ⟨fun hp => by rw [h.1 hp]; ring, fun hp => ?_⟩
  exact ⟨congrArg (t * ·) (h.2 hp).1, congrArg (t * ·) (h.2 hp).2⟩

lemma mul_right (h : Comb p a b x u v) (t : R) : Comb p a b (x*t) (u*t) (v*t) := by
  simpa only [mul_comm t] using h.mul_left t

lemma sum {α : Type*} {s : Finset α} {A B C : α → R}
    (h : ∀ i ∈ s, Comb p a b (A i) (B i) (C i)) :
    Comb p a b (∑ i ∈ s, A i) (∑ i ∈ s, B i) (∑ i ∈ s, C i) := by
  refine ⟨fun hp => ?_, fun hp =>
    ⟨sum_congr rfl fun i hi => ((h i hi).2 hp).1, sum_congr rfl fun i hi => ((h i hi).2 hp).2⟩⟩
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i hi => (h i hi).1 hp

variable {T : ι → ι → Prop} {y : ι} {K A B : Finset ι → R}

/-- 互斥条件保证乘积中恰有一个因子含锚块。 -/
lemma prod (hr : ∀ i, T i i) {𝒴 : Finset (Finset ι)} (hY : PW (Apart T) id 𝒴)
    (h : ∀ X, Comb (y ∈ X) a b (K X) (A X) (B X)) (hy : y ∈ U 𝒴) :
    ∏ X ∈ 𝒴, K X = a * (∏ X ∈ 𝒴, A X) + b * (∏ X ∈ 𝒴, B X) := by
  obtain ⟨X, hX, hyX⟩ := mem_U.1 hy
  have ho (Y) (hY' : Y ∈ 𝒴.erase X) : y ∉ Y := fun hmem =>
    hY Y (mem_of_mem_erase hY') X hX (mem_erase.1 hY').1 y hmem y hyX (hr y)
  have hA : ∏ Y ∈ 𝒴.erase X, K Y = ∏ Y ∈ 𝒴.erase X, A Y :=
    prod_congr rfl fun Y hY' => ((h Y).2 (ho Y hY')).1
  have hB : ∏ Y ∈ 𝒴.erase X, K Y = ∏ Y ∈ 𝒴.erase X, B Y :=
    prod_congr rfl fun Y hY' => ((h Y).2 (ho Y hY')).2
  rw [← mul_prod_erase _ K hX, ← mul_prod_erase _ A hX, ← mul_prod_erase _ B hX,
    ← hA, ← hB, (h X).1 hyX]
  ring

variable {Λ : Finset ι} {q : ι → ι} {c : ℝ →+* R} {E : R → ℝ} {I : R → Prop}
  {Loc : Finset ι → Subring R} {r s : ℝ} {P : ι → R}

/-- 归并中只需两个原活动度的可积性，无须先控制线性组合的范数。 -/
theorem reblock (hr : ∀ i, T i i) (hy : y ∈ Λ) (hE : Fluct T c E I Loc)
    (w : ι → ℝ) (hw : w y = 0) (hp : P y = 0)
    (h : ∀ X, Comb (y ∈ X) (c r) (c s) (K X) (A X) (B X))
    (hA : ∀ 𝒞 ⊆ (polys Λ).disjSum Λ, Ok T 𝒞 →
      I ((∏ X ∈ 𝒞.toLeft, A X) * ∏ i ∈ 𝒞.toRight, P i))
    (hB : ∀ 𝒞 ⊆ (polys Λ).disjSum Λ, Ok T 𝒞 →
      I ((∏ X ∈ 𝒞.toLeft, B X) * ∏ i ∈ 𝒞.toRight, P i)) (Z : Finset ι) :
    Comb (q y ∈ Z) r s (𝒮 q T T Λ E w K P Z) (𝒮 q T T Λ E w A P Z)
      (𝒮 q T T Λ E w B P Z) := by
  unfold 𝒮 Extraction.act
  refine Comb.sum fun 𝒞 h𝒞 => ?_
  obtain ⟨h₁, hZ⟩ := mem_filter.1 h𝒞
  have hsub := mem_powerset.1 (mem_filter.1 h₁).1
  unfold wgt
  split_ifs with hok
  swap
  · exact Comb.zero
  by_cases hocc : q y ∈ Z ∧ y ∉ occ 𝒞
  · have hm : y ∈ units q Λ (supp (cl q) 𝒞) \ occ 𝒞 :=
      Finset.mem_sdiff.2 ⟨mem_filter.2 ⟨hy, hZ.symm ▸ hocc.1⟩, hocc.2⟩
    simp only [wt, prod_eq_zero hm hw, mul_zero]
    exact Comb.zero
  refine Comb.mul_right ⟨fun hq => ?_, fun hq => ?_⟩ _
  · by_cases hleft : y ∈ U 𝒞.toLeft
    · have he := (Comb.prod hr hok.1 h hleft)
      rw [he, add_mul, mul_assoc, mul_assoc, hE.add (hE.int_const r (hA _ hsub hok))
        (hE.int_const s (hB _ hsub hok)), hE.const, hE.const]
    by_cases hright : y ∈ 𝒞.toRight
    · have hz : E 0 = 0 := by simpa using hE.const 0 0
      rw [prod_eq_zero hright hp, mul_zero, mul_zero, mul_zero, hz, mul_zero, mul_zero, add_zero]
    · exfalso
      exact hleft (by
        have : y ∈ occ 𝒞 := Classical.byContradiction fun hn => hocc ⟨hq, hn⟩
        exact (mem_union.1 this).resolve_right hright)
  · have ho (X) (hX : X ∈ 𝒞.toLeft) : y ∉ X := fun h' => hq
      (hZ ▸ mem_supp_cl (q := q) (mem_union_left _ (mem_U.2 ⟨X,hX,h'⟩) : y ∈ occ 𝒞))
    have ha : ∏ X ∈ 𝒞.toLeft, K X = ∏ X ∈ 𝒞.toLeft, A X :=
      prod_congr rfl fun X hX => ((h X).2 (ho X hX)).1
    have hb : ∏ X ∈ 𝒞.toLeft, K X = ∏ X ∈ 𝒞.toLeft, B X :=
      prod_congr rfl fun X hX => ((h X).2 (ho X hX)).2
    exact ⟨by rw [ha], by rw [hb]⟩

/-- 抽取中若锚块只落在小集而不在任一 K̃ 上，新的背景权为零。 -/
theorem extraction (hr : ∀ i, T i i) (w : ι → R) (hw : w y = 0)
    (h : ∀ X, Comb (y ∈ X) a b (K X) (A X) (B X))
    (f fi : Finset ι → ι → R) (S : Finset (Finset ι)) (Z : Finset ι) :
    Comb (y ∈ Z) a b (extr T Λ w K f fi S Z) (extr T Λ w A f fi S Z)
      (extr T Λ w B f fi S Z) := by
  have ht (X) : Comb (y ∈ X) a b (Kt T w K f S X) (Kt T w A f S X) (Kt T w B f S X) := by
    unfold Kt
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · simp only [wt, prod_eq_zero hx hw, zero_mul, sub_zero, (h X).1 hx]
    · exact ⟨by rw [((h X).2 hx).1], by rw [((h X).2 hx).2]⟩
  unfold extr Extraction.act
  refine Comb.sum fun 𝒞 h𝒞 => ?_
  have hZ := (mem_filter.1 h𝒞).2
  unfold term
  split_ifs with hok
  swap
  · exact Comb.zero
  by_cases hleft : y ∈ U 𝒞.toLeft
  · have hz : y ∈ Z := hZ ▸ (by
      obtain ⟨X,hX,hx⟩ := mem_U.1 hleft
      exact mem_biUnion.2 ⟨_,mem_toLeft.1 hX,hx⟩)
    exact ((Comb.mul_left ⟨fun _ => Comb.prod hr hok.1 ht hleft, fun hn => False.elim (hn hz)⟩
      _).mul_right _)
  · by_cases hz : y ∈ Z
    · have hn : newW w f S y = 0 := by rw [newW, hw, zero_mul]
      have hm := Finset.mem_sdiff.2 ⟨hZ.symm ▸ hz, hleft⟩
      simp only [wt, prod_eq_zero hm hn, zero_mul]
      exact Comb.zero
    · have ho (X) (hX : X ∈ 𝒞.toLeft) : y ∉ X := fun hx => hleft (mem_U.2 ⟨X,hX,hx⟩)
      refine Comb.mul_right (Comb.mul_left ⟨fun hp => False.elim (hz hp), fun _ => ?_⟩ _) _
      exact ⟨prod_congr rfl fun X hX => ((ht X).2 (ho X hX)).1,
        prod_congr rfl fun X hX => ((ht X).2 (ho X hX)).2⟩

/-- 含涨落、抽取和边界修正的完整一步。 -/
theorem knew (hr : ∀ i, T i i) (hy : y ∈ Λ) (hE : Fluct T c E I Loc)
    (w : ι → ℝ) (hw : w y = 0) (hp : P y = 0)
    (h : ∀ X, Comb (y ∈ X) (c r) (c s) (K X) (A X) (B X))
    (hA : ∀ 𝒞 ⊆ (polys Λ).disjSum Λ, Ok T 𝒞 →
      I ((∏ X ∈ 𝒞.toLeft, A X) * ∏ i ∈ 𝒞.toRight, P i))
    (hB : ∀ 𝒞 ⊆ (polys Λ).disjSum Λ, Ok T 𝒞 →
      I ((∏ X ∈ 𝒞.toLeft, B X) * ∏ i ∈ 𝒞.toRight, P i))
    (f fi : Finset ι → ι → ℝ) (S : Finset (Finset ι)) (v cst : ι → ℝ)
    (hv : v (q y) = 0) (Z : Finset ι) :
    Comb (q y ∈ Z) r s (Knew T q Λ S E w K P f fi v cst Z)
      (Knew T q Λ S E w A P f fi v cst Z) (Knew T q Λ S E w B P f fi v cst Z) := by
  have hw' : vL q Λ w (q y) = 0 := prod_eq_zero (mem_filter.2 ⟨hy, rfl⟩) hw
  have hp' : P₃ q Λ S w f v cst (q y) = 0 := by
    rw [P₃, newW, hw', hv, zero_mul, mul_zero, sub_zero]
  have h₂ := Comb.extraction (Λ := Λ.image q) hr _ hw'
    (Comb.reblock (q := q) hr hy hE w hw hp h hA hB) f fi S
  exact (Comb.reblock (q := id) hr (mem_image_of_mem q hy) (fluct_id T)
    (fun l => cst l * v l) (by rw [hv, mul_zero]) hp' h₂
    (fun _ _ _ => trivial) (fun _ _ _ => trivial) Z).mul_left _

end Comb
end ConformalPhi4.Ins
