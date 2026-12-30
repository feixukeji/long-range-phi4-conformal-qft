import ConformalQFT.SpinUniquenessInsert

/-! Bounded cost of complete fusion in a block. The constant is uniform
in all exterior multiplicities and in the size of the ambient graph. -/

namespace ConformalQFT.Lattice.Uniqueness.Tangle
open MeasureTheory Set Filter Topology
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
variable {V Y W : Type} {e : Y → Bond V} {f : W → Bond V} {B : Set V}
  {a g : ℝ} {hg : 0 < g} {M : ℕ}

section
variable [Fintype Y] [DecidableEq V]

lemma degree_le (h : (incident B e).card ≤ M) (v : V) (hv : v ∈ B) :
    Fintype.card (Ends e v) ≤ M * 2 := by
  let F (p : Ends e v) : ↥(incident B e) × Bit :=
    (⟨p.val.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, touches_end v hv p⟩⟩,p.val.2)
  have hf : Function.Injective F := by
    intro p q he
    have h1 := congrArg (fun z => z.1.val) he
    have h2 := congrArg Prod.snd he
    exact Subtype.ext (Prod.ext h1 h2)
  refine (Fintype.card_le_of_injective F hf).trans ?_
  simpa [Bit,ZMod.card] using Nat.mul_le_mul_right 2 h

end

lemma choice_card (a : ℝ) {g : ℝ} (hg : 0 < g) (M : ℕ) :
    ∃ N ≥ (1:ℕ), ∀ (ι : Type) [Fintype ι], Fintype.card ι ≤ M →
      Fintype.card (Choice a hg ι) ≤ N := by
  let F (i : Fin (M+1)) := Fintype.card (Choice a hg (Fin i.val))
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image F Finset.univ_nonempty
  refine ⟨max 1 (F i),le_max_left _ _,fun ι hι hM => ?_⟩
  let j : Fin (M+1) := ⟨Fintype.card ι,Nat.lt_succ_of_le hM⟩
  obtain ⟨l,_⟩ := transport a hg (Fintype.equivFin ι)
  exact (Fintype.card_congr l).trans_le ((hi j (Finset.mem_univ _)).trans (le_max_right _ _))

variable [Fintype V] [Fintype Y] [Fintype W] [DecidableEq V] [DecidableEq Y] [DecidableEq W]

def forkMass (a : ℝ) {g : ℝ} (hg : 0 < g) (e : Y → Bond V) (B : Set V) :=
  ∑ q : Diagram a hg e, volumeWeight q * ind (fork (wiring q) B)

def joined (P : Wiring (Ends e)) (B : Set V) := fork P B ∧ ∃ i, collapsed P B i

def joinedMass (a : ℝ) {g : ℝ} (hg : 0 < g) (e : Y → Bond V) (B : Set V) :=
  ∑ q : Diagram a hg e, volumeWeight q * ind (joined (wiring q) B)

lemma forkMass_bounds (a : ℝ) {g : ℝ} (hg : 0 < g) (e : Y → Bond V) (B : Set V) :
    0 ≤ forkMass a hg e B ∧ forkMass a hg e B ≤ ∑ q : Diagram a hg e, volumeWeight q :=
  ⟨Finset.sum_nonneg fun _ _ => mul_nonneg (volumeWeight_nn _) (ind_nn _),
    Finset.sum_le_sum fun _ _ => mul_le_of_le_one_right (volumeWeight_nn _) (ind_le _)⟩

lemma joinedMass_nn (a : ℝ) {g : ℝ} (hg : 0 < g) (e : Y → Bond V) (B : Set V) :
    0 ≤ joinedMass a hg e B :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (volumeWeight_nn _) (ind_nn _)

private lemma inject_sum {X Z : Type} [Fintype X] [Fintype Z] (F : X → Z)
    (hF : Function.Injective F) (u : X → ℝ) (v : Z → ℝ) (hv : ∀ z, 0 ≤ v z)
    (h : ∀ x, u x ≤ v (F x)) : ∑ x, u x ≤ ∑ z, v z := by
  refine (Finset.sum_le_sum (s := Finset.univ) fun x _ => h x).trans ?_
  rw [← Finset.sum_image (f := v) hF.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => hv _)

omit [DecidableEq Y] [DecidableEq W] in
private lemma price_bound {q : Diagram a hg e} {r : Diagram a hg f} {C : ℝ} (hc : 1 ≤ C)
    (hB : Fintype.card B ≤ M) (he : ∀ v ∉ B, charge (r v) = charge (q v))
    (h1 : ∀ v ∈ B, charge (q v) ≤ C) (h2 : ∀ v ∈ B, 1 ≤ C * charge (r v)) :
    price q ≤ (C*C)^M * price r := by
  have hc' := zero_le_one.trans hc
  let D (v : V) := if v ∈ B then C*C else 1
  have h (v : V) : charge (q v) ≤ D v * charge (r v) := by
    by_cases hv : v ∈ B
    · rw [show D v = C*C from if_pos hv,mul_assoc]
      exact (h1 v hv).trans (le_mul_of_one_le_right hc' (h2 v hv))
    rw [show D v = 1 from if_neg hv,one_mul,he v hv]
  refine (Finset.prod_le_prod (s := Finset.univ) (fun _ _ => charge_nn _) (fun v _ => h v)).trans ?_
  rw [Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_right ?_ (price_nn r)
  unfold D
  rw [← Finset.prod_filter, Finset.prod_const]
  apply pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hc hc)
  simpa using hB

lemma insertion_bound (a : ℝ) {g : ℝ} (hg : 0 < g) (M : ℕ) :
    ∃ C > (0:ℝ), ∀ {V Y W : Type} [Fintype V] [Fintype Y] [Fintype W]
      [DecidableEq V] [DecidableEq Y] [DecidableEq W]
      {e : Y → Bond V} {f : W → Bond V} {B : Set V} (l : Y ↪ W)
      (_h : ∀ y, f (l y) = e y), (∀ y, y ∉ range l → inside f B y) →
      Fintype.card B ≤ M → (incident B e).card ≤ M → (incident B f).card ≤ M →
      (∀ v ∈ B, Even (Fintype.card (Ends e v)) → Even (Fintype.card (Ends f v))) →
      (∀ Q : Wiring (Ends f), (∀ v ∈ B, Q v = ⊤) → ∃ y, collapsed Q B y) →
      forkMass a hg e B ≤ C * joinedMass a hg f B := by
  obtain ⟨A,hA,ha⟩ := total_cost a hg (M*2)
  obtain ⟨L,hL,hl⟩ := fusion_cost a hg (M*2)
  obtain ⟨N,hN,hn⟩ := choice_card a hg (M*2)
  let C := max A L
  have hc : 1 ≤ C := hA.trans (le_max_left _ _)
  let K := (C*C)^M * 2^M
  have hK : 0 < K := by unfold K; have : 0 < C := zero_lt_one.trans_le hc; positivity
  refine ⟨((N:ℝ)^M) * K,by have : 0 < N := hN; positivity,?_⟩
  intro V Y W hV hY hW dV dY dW e f B l h hs hB he hf heven hcol
  by_cases hem : Nonempty (Diagram a hg e)
  case neg =>
    have := not_nonempty_iff.mp hem
    rw [forkMass,Fintype.sum_empty]
    exact mul_nonneg (mul_nonneg (by positivity) hK.le) (joinedMass_nn ..)
  obtain ⟨q0⟩ := hem
  have ht (v : V) (hv : v ∉ B) := transport a hg
    (Equiv.ofBijective _ ⟨restrict_inj l h v,outside_surj l h hs v hv⟩)
  choose E hE using ht
  have hu (v : V) (hv : v ∈ B) := hl (Ends f v) (degree_le hf v hv)
    (heven v hv (chosen_even_degree (q0 v)))
  choose u hu using hu
  let replaceQ (q : Diagram a hg e) : Diagram a hg f := fun v =>
    if h : v ∈ B then u v h else E v h (q v)
  let Z := (v : B) → Choice a hg (Ends e v.val)
  let F (q : Diagram a hg e) : Z × Diagram a hg f := (fun v => q v.val,replaceQ q)
  have hi : Function.Injective F := by
    intro q r hqr
    funext v
    by_cases hv : v ∈ B
    · exact congrFun (congrArg Prod.fst hqr) ⟨v,hv⟩
    have hh := congrFun (congrArg Prod.snd hqr) v
    exact (E v hv).injective (by simpa only [F,replaceQ,dif_neg hv] using hh)
  have hz : Fintype.card Z ≤ N^M := by
    unfold Z
    rw [Fintype.card_pi]
    refine le_trans (Finset.prod_le_prod' (fun v _ => hn _ (degree_le he v.val v.property))) ?_
    rw [Finset.prod_const,Finset.card_univ]
    exact Nat.pow_le_pow_right hN hB
  let G (r : Diagram a hg f) := volumeWeight r * ind (joined (wiring r) B)
  have hG (r) : 0 ≤ G r := mul_nonneg (volumeWeight_nn _) (ind_nn _)
  refine le_trans (b := ∑ z : Z × Diagram a hg f, K * G z.2)
    (inject_sum F hi _ _ (fun z => mul_nonneg hK.le (hG _)) ?_) ?_
  · intro q
    let r := replaceQ q
    have hq : extendsOutside l h B (wiring q) (wiring r) := by
      intro v hv p p'
      change (chosen (r v)).r _ _ ↔ (chosen (q v)).r p p'
      rw [show r v = E v hv (q v) by exact dif_neg hv]
      exact (hE v hv (q v)).2 p p'
    have hfull (v : V) (hv : v ∈ B) : wiring r v = ⊤ := by
      simp only [wiring,r,replaceQ,dif_pos hv]
      exact (hu v hv).1
    change volumeWeight q * _ ≤ K * G r
    by_cases hb : fork (wiring q) B
    case neg =>
      rw [ind_not hb,mul_zero]
      exact mul_nonneg hK.le (hG _)
    have hj : joined (wiring r) B := ⟨fork_insert l h hs hq hfull hb,hcol _ hfull⟩
    unfold G
    rw [ind_of hb,ind_of hj,mul_one,mul_one,volumeWeight,volumeWeight]
    have hp : price q ≤ (C*C)^M * price r := by
      refine price_bound hc hB ?_ ?_ ?_
      · intro v hv
        simp only [r,replaceQ,dif_neg hv]
        exact (hE v hv (q v)).1
      · intro v hv
        exact (Finset.single_le_sum (f := fun i : Choice a hg (Ends e v) => charge i)
          (fun _ _ => charge_nn _) (Finset.mem_univ (q v))).trans
            ((ha _ (degree_le he _ hv)).trans (le_max_left _ _))
      intro v hv
      simp only [r,replaceQ,dif_pos hv]
      exact (hu v hv).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (charge_nn _))
    have hm : mult (wiring q) ≤ 2^M * mult (wiring r) :=
      (mult_insert l h hs hq).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
        (by norm_num) he) (by rw [mult_eq]; positivity))
    unfold K
    rw [mul_mul_mul_comm ((C*C)^M)]
    exact mul_le_mul hp hm (by rw [mult_eq]; positivity) ((price_nn _).trans hp)
  · rw [Fintype.sum_prod_type]
    dsimp only
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hz) hK.le) (joinedMass_nn ..)

end
end ConformalQFT.Lattice.Uniqueness.Tangle
