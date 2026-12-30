import ConformalQFT.SpinUniquenessTriple
import ConformalQFT.SpinUniquenessSeries

/-! Symmetrized local weights. Every labelling of the ports has the same
law and the probability of complete fusion is positive at every bounded
even degree, uniformly over the labellings. -/

namespace ConformalQFT.Lattice.Uniqueness.Tangle
open MeasureTheory Set Filter Topology
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
variable {ι ξ : Type} [Fintype ι] [Fintype ξ]

lemma raw_law (ι : Type) [Fintype ι] (a : ℝ) {g : ℝ} (hg : 0 < g) :
    ∃ (J : Type) (_ : Fintype J) (P : J → Setoid ι) (w : J → ℝ),
      (∀ j, evenBlocks (P j)) ∧ (∀ j, 0 ≤ w j) ∧
      (Even (Fintype.card ι) → ∃ j, P j = ⊤ ∧ 0 < w j) ∧
      ∀ u : ι → Bit, vertex a g u = ∑ j, if compatible (P j) u then w j else 0 := by
  by_cases h : Even (Fintype.card ι)
  · obtain ⟨J,hJ,H,w,hH,hw,⟨j,hj,hp⟩,he⟩ := vertex_fusion a hg h
    refine ⟨J,hJ,fun j => partition (H j),w,fun j => even_of_sum _ (hH j), hw,
      fun _ => ⟨j,?_,hp⟩,fun u => ?_⟩
    · change partition (H j) = ⊤
      rw [hj]
      ext i k
      exact ⟨fun _ => trivial,fun _ u hu => (mem_fused u).mp hu i k⟩
    · rw [he]
      simp only [mask,compatible_iff,mul_ite,mul_one,mul_zero]
  obtain ⟨J,hJ,P,w,he,hw,hm⟩ := vertex_partitions ι a hg
  exact ⟨J,hJ,P,w,he,hw,fun h' => (h h').elim,hm⟩

def types (a : ℝ) {g : ℝ} (hg : 0 < g) (n : ℕ) := (raw_law (Fin n) a hg).choose

instance types_fintype (a : ℝ) {g : ℝ} (hg : 0 < g) (n : ℕ) : Fintype (types a hg n) :=
  (raw_law (Fin n) a hg).choose_spec.choose

def blocks (a : ℝ) {g : ℝ} (hg : 0 < g) (n : ℕ) : types a hg n → Setoid (Fin n) :=
  (raw_law (Fin n) a hg).choose_spec.choose_spec.choose

def cost (a : ℝ) {g : ℝ} (hg : 0 < g) (n : ℕ) : types a hg n → ℝ :=
  (raw_law (Fin n) a hg).choose_spec.choose_spec.choose_spec.choose

lemma laws (a : ℝ) {g : ℝ} (hg : 0 < g) (n : ℕ) :
    (∀ j, evenBlocks (blocks a hg n j)) ∧ (∀ j, 0 ≤ cost a hg n j) ∧
    (Even n → ∃ j, blocks a hg n j = ⊤ ∧ 0 < cost a hg n j) ∧
    ∀ u, vertex a g u =
      ∑ j, if compatible (blocks a hg n j) u then cost a hg n j else 0 := by
  have h := (raw_law (Fin n) a hg).choose_spec.choose_spec.choose_spec.choose_spec
  exact ⟨h.1,h.2.1,fun he => h.2.2.1 (by simpa using he),h.2.2.2⟩

abbrev Choice (a : ℝ) {g : ℝ} (hg : 0 < g) (ι : Type) [Fintype ι] :=
  (ι ≃ Fin (Fintype.card ι)) × types a hg (Fintype.card ι)

scoped instance (priority := high) choiceFintype (a : ℝ) {g : ℝ} (hg : 0 < g) (ι : Type)
    [Fintype ι] : Fintype (Choice a hg ι) :=
  inferInstanceAs (Fintype ((ι ≃ Fin (Fintype.card ι)) × types a hg (Fintype.card ι)))

variable {a g : ℝ} {hg : 0 < g}

def chosen (q : Choice a hg ι) : Setoid ι :=
  Setoid.comap q.1 (blocks a hg _ q.2)

def charge (q : Choice a hg ι) :=
  cost a hg _ q.2 / Fintype.card (ι ≃ Fin (Fintype.card ι))

lemma chosen_even (q : Choice a hg ι) : evenBlocks (chosen q) := by
  intro i
  have h := (laws a hg _).1 q.2 (q.1 i)
  convert! h using 2
  refine Finset.card_bij (fun x _ => q.1 x) (fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h => q.1.injective h) ?_
  intro y hy
  obtain ⟨x,rfl⟩ := q.1.surjective y
  exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hy).2⟩,rfl⟩

lemma charge_nn (q : Choice a hg ι) : 0 ≤ charge q :=
  div_nonneg ((laws a hg _).2.1 _) (by positivity)

lemma chosen_formula (a : ℝ) {g : ℝ} (hg : 0 < g) (u : ι → Bit) :
    vertex a g u = ∑ j : Choice a hg ι, if compatible (chosen j) u then charge j else 0 := by
  let n := Fintype.card ι
  let L := ι ≃ Fin n
  have : Nonempty L := ⟨Fintype.equivFin ι⟩
  have hc : 0 < (Fintype.card L : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [Fintype.sum_prod_type]
  have he (l : L) (j : types a hg n) :
      compatible (chosen (a := a) (hg := hg) (l,j)) u ↔ compatible (blocks a hg n j) (u ∘ l.symm) := by
    constructor
    · intro h i k hik
      refine h _ _ ?_
      change (blocks a hg n j).r (l (l.symm i)) (l (l.symm k))
      rwa [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    · intro h i k hik
      exact (congrArg u (l.symm_apply_apply i)).symm.trans
        ((h (l i) (l k) hik).trans (congrArg u (l.symm_apply_apply k)))
  have hv (l : L) : vertex a g (u ∘ l.symm) = vertex a g u := by
    unfold vertex
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    dsimp only
    exact congrArg (density a g v * ·) (l.symm.prod_comp (fun i => v (u i)))
  have ht (l : L) :
      (∑ j, if compatible (chosen (a := a) (hg := hg) (l,j)) u then charge (l,j) else 0) =
        vertex a g u / Fintype.card L := by
    conv_rhs => rw [← hv l,(laws a hg n).2.2.2,Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [he]
    split
    · rfl
    · rw [zero_div]
  simp_rw [ht,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact (mul_div_cancel₀ _ hc.ne').symm

lemma chosen_total (a : ℝ) {g : ℝ} (hg : 0 < g) (ι : Type) [Fintype ι] :
    (∑ j : Choice a hg ι, charge j) = vertex a g (0 : ι → Bit) := by
  rw [chosen_formula a hg]
  exact Finset.sum_congr rfl fun j _ => (if_pos (show compatible (chosen j) 0 from
    fun _ _ _ => rfl)).symm

lemma chosen_fused (a : ℝ) {g : ℝ} (hg : 0 < g) (h : Even (Fintype.card ι)) :
    ∃ j : Choice a hg ι, chosen j = ⊤ ∧ 0 < charge j := by
  obtain ⟨j,hj,hp⟩ := (laws a hg _).2.2.1 h
  let l := Fintype.equivFin ι
  have : Nonempty (ι ≃ Fin (Fintype.card ι)) := ⟨l⟩
  refine ⟨(l,j),?_,div_pos hp (Nat.cast_pos.mpr Fintype.card_pos)⟩
  change Setoid.comap l (blocks a hg _ j) = ⊤
  rw [hj]
  rfl

lemma transport (a : ℝ) {g : ℝ} (hg : 0 < g) (l : ι ≃ ξ) :
    ∃ E : Choice a hg ι ≃ Choice a hg ξ, ∀ q,
      charge (E q) = charge q ∧ ∀ i j, (chosen (E q)).r (l i) (l j) ↔ (chosen q).r i j := by
  suffices ∀ m n : ℕ, m = n →
      ∃ E : ((ι ≃ Fin m) × types a hg m) ≃ ((ξ ≃ Fin n) × types a hg n),
      ∀ q, cost a hg n (E q).2 / Fintype.card (ξ ≃ Fin n) =
        cost a hg m q.2 / Fintype.card (ι ≃ Fin m) ∧ ∀ i j,
          (blocks a hg n (E q).2).r ((E q).1 (l i)) ((E q).1 (l j)) ↔
          (blocks a hg m q.2).r (q.1 i) (q.1 j) from this _ _ (Fintype.card_congr l)
  rintro m _ rfl
  let e := l.equivCongr (Equiv.refl (Fin m))
  refine ⟨e.prodCongr (Equiv.refl _),fun q => ?_⟩
  simp [e, Fintype.card_congr (l.equivCongr (Equiv.refl (Fin m)))]
  exact fun _ _ => Iff.rfl

lemma chosen_even_degree (q : Choice a hg ι) : Even (Fintype.card ι) := by
  have ht := even_sum _ (chosen_even q) (u := 1) (fun _ _ _ => rfl)
  simpa only [Pi.one_apply, Finset.sum_const, Finset.card_univ,nsmul_eq_mul,mul_one,
    ZMod.natCast_eq_zero_iff_even] using ht

lemma fusion_cost (a : ℝ) {g : ℝ} (hg : 0 < g) (M : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ (ι : Type) [Fintype ι], Fintype.card ι ≤ M →
      Even (Fintype.card ι) → ∃ q : Choice a hg ι, chosen q = ⊤ ∧ 1 ≤ C * charge q := by
  have h (i : Fin (M+1)) : ∃ D : ℝ, 1 ≤ D ∧ (Even i.val →
      ∃ q : Choice a hg (Fin i.val), chosen q = ⊤ ∧ 1 ≤ D * charge q) := by
    by_cases he : Even i.val
    · obtain ⟨q,hq,hp⟩ := chosen_fused a hg (ι := Fin i.val) (by simpa using he)
      exact ⟨max 1 (charge q)⁻¹,le_max_left _ _,fun _ => ⟨q,hq,
        (inv_mul_cancel₀ hp.ne').symm.trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le)⟩⟩
    exact ⟨1,le_rfl,fun h' => (he h').elim⟩
  choose D hD h using h
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image D Finset.univ_nonempty
  refine ⟨D i,hD i,fun ι hι hM hEven => ?_⟩
  let j : Fin (M+1) := ⟨Fintype.card ι,Nat.lt_succ_of_le hM⟩
  obtain ⟨q,hq,hp⟩ := h j hEven
  obtain ⟨E,hE⟩ := transport a hg (Fintype.equivFin ι).symm
  refine ⟨E q,?_,?_⟩
  · ext x y
    obtain ⟨x,rfl⟩ := (Fintype.equivFin ι).symm.surjective x
    obtain ⟨y,rfl⟩ := (Fintype.equivFin ι).symm.surjective y
    rw [(hE q).2,hq]
    exact iff_of_true trivial trivial
  rw [(hE q).1]
  exact hp.trans (mul_le_mul_of_nonneg_right (hi _ (Finset.mem_univ _)) (charge_nn _))

lemma total_cost (a : ℝ) {g : ℝ} (hg : 0 < g) (M : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ (ι : Type) [Fintype ι], Fintype.card ι ≤ M →
      (∑ q : Choice a hg ι, charge q) ≤ C := by
  let F (i : Fin (M+1)) := vertex a g (0 : Fin i.val → Bit)
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image F Finset.univ_nonempty
  refine ⟨max 1 (F i),le_max_left _ _,fun ι hι hM => ?_⟩
  rw [chosen_total]
  let j : Fin (M+1) := ⟨Fintype.card ι,Nat.lt_succ_of_le hM⟩
  refine le_trans (le_of_eq ?_) ((hi j (Finset.mem_univ j)).trans (le_max_right _ _))
  simp [F,vertex,j]

end
end ConformalQFT.Lattice.Uniqueness.Tangle
