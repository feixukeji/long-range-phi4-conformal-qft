import ConformalQFT.SpinUniquenessFork

/-! The factorial moment formula for the occurrence process. Marks select
distinct slots, but their bonds and their lattice endpoints may coincide. -/

namespace ConformalQFT.Lattice.Uniqueness.Tangle
open MeasureTheory Set Filter Topology
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
variable {V Y Z : Type} {n : ℕ}

def lift (l : Z ↪ Y) (b : Z → Bit) : Y → Bit := Function.extend l b 0

@[simp] lemma lift_self (l : Z ↪ Y) (b : Z → Bit) (i : Z) : lift l b (l i) = b i :=
  l.injective.extend_apply _ _ _

lemma lift_other (l : Z ↪ Y) (b : Z → Bit) {i : Y} (hi : i ∉ range l) : lift l b i = 0 :=
  Function.extend_apply' _ _ _ hi

lemma lift_zero (l : Z ↪ Y) : lift l 0 = 0 := by
  funext i
  by_cases hi : i ∈ range l
  · obtain ⟨j,rfl⟩ := hi
    rw [lift_self]
    rfl
  exact lift_other _ _ hi

variable [Fintype Z]
lemma lift_slots {k : ℕ} (h : Fintype.card Z = k) (l : Z ↪ Fin (n+k)) (b : Z → Bit) :
    lift l b = fill h l b 0 := by
  funext i
  rcases slots_cover h l i with ⟨z,rfl⟩|⟨y,rfl⟩
  · rw [lift_self, fill_left]
  rw [fill_right]
  refine lift_other _ _ ?_
  rintro ⟨z,he⟩
  have : (Sum.inl z : Z ⊕ Fin n) = .inr y := (slots h l).injective he
  contradiction

lemma fill_observable {k : ℕ} (h : Fintype.card Z = k) (l : Z ↪ Fin (n+k))
    (w : Z → Bond V) (e : Fin n → Bond V) (b d : Z → Bit) (u : Field V) :
    observable (fill h l w e) (lift l b) (lift l d) u =
      observable w b d u * observable e 0 0 u := by
  rw [lift_slots h,lift_slots h,observable,← (slots h l).prod_comp,Fintype.prod_sum_type]
  simp only [fill,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
  rfl

variable [Fintype Y] [Fintype V] [DecidableEq Y] [DecidableEq V] [DecidableEq Z]

def marked (D : Bond V → Prop) (b d : Z → Bit) (e : Y → Bond V) (P : Wiring (Ends e)) :=
  ∑ l : Z ↪ Y, (∏ z, ind (D (e (l z)))) * score P (lift l b) (lift l d)

def sumObs (D : Bond V → Prop) (κ : Bond V → ℝ) (b d : Bit) (u : Field V) :=
  ∑ z, ind (D z) * κ z * factor z b d u

def marks (D : Bond V → Prop) (_b _d : Z → Bit) (κ : Bond V → ℝ) (w : Z → Bond V) :=
  (∏ z, ind (D (w z))) * ∏ z, κ (w z)

lemma marked_order (a : ℝ) {g : ℝ} (hg : 0 < g) (κ : Bond V → ℝ)
    (D : Bond V → Prop) (b d : Z → Bit) (n : ℕ) :
    avg a hg κ (fun _ e => marked D b d e) (n+Fintype.card Z) =
    ∑ w : Z → Bond V, marks D b d κ w * sumTerm (fun _ => a) g κ w b d n := by
  let k := Fintype.card Z
  let L := Z ↪ Fin (n+k)
  let h : Fintype.card Z = k := rfl
  let F (l : L) (f : Fin (n+k) → Bond V) :=
    ∫ u, weight (fun _ => a) g u * observable f (lift l b) (lift l d) u
  let G (l : L) (f : Fin (n+k) → Bond V) :=
    coeff κ f * ((∏ z, ind (D (f (l z)))) * F l f)
  let A := fun l : L => ∑ f, G l f
  have he : avg a hg κ (fun _ e => marked D b d e) (n+k) = ∑ l : L, A l := by
    unfold A G avg marked
    rw [Finset.sum_comm (s := Finset.univ (α := L))]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold F
    rw [score_integral a hg,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  let T := ∑ w : Z → Bond V, marks D b d κ w * sumTerm (fun _ => a) g κ w b d n
  have he' (l : L) : Fintype.card L * A l = T := by
    unfold A
    rw [← (slotEquiv (X := Bond V) h l).sum_comp,Fintype.sum_prod_type,Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    unfold sumTerm
    rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    change (Fintype.card L:ℝ) * G l (fill h l w e) = _
    unfold G F marks
    simp only [fill_left h l w e,fill_observable h l w e]
    rw [← mul_assoc,slot_coeff]
    ring
  rw [he]
  apply mul_left_cancel₀ (slot_count h n).ne'
  change (Fintype.card L:ℝ) * (∑ l, A l) = Fintype.card L * T
  simp_rw [Finset.mul_sum, he', Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

omit [DecidableEq Y] [DecidableEq V] in
lemma full_int (a : V → ℝ) {g : ℝ} (hg : 0 < g) (κ : Bond V → ℝ) (e : Y → Bond V)
    (b d : Y → Bit) : Integrable (fun u => fullWeight a g κ u * observable e b d u) := by
  have hc := ((weight_cont a g).mul (interaction_cont κ).rexp).mul (obs_cont e b d)
  refine (absolute_int a hg κ e b d).mono' hc.aestronglyMeasurable (ae_of_all _ fun u => ?_)
  dsimp only [fullWeight]
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (weight_pos _ _ _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_eq_abs,mul_right_comm]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_abs_self _))
    (mul_nonneg (weight_pos _ _ _).le (abs_nonneg _))

omit [DecidableEq V] in
lemma sumObs_prod (D : Bond V → Prop) (b d : Z → Bit) (κ : Bond V → ℝ) (u : Field V) :
    (∏ z, sumObs D κ (b z) (d z) u) = ∑ w, marks D b d κ w * observable w b d u := by
  unfold sumObs marks observable
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

omit [DecidableEq V] in
lemma sumObs_int (a : ℝ) {g : ℝ} (hg : 0 < g) (κ : Bond V → ℝ)
    (D : Bond V → Prop) (b d : Z → Bit) :
    Integrable (fun u => fullWeight (fun _ => a) g κ u * ∏ z, sumObs D κ (b z) (d z) u) ∧
    (∫ u, fullWeight (fun _ => a) g κ u * ∏ z, sumObs D κ (b z) (d z) u) =
      ∑ w, marks D b d κ w * ∫ u, fullWeight (fun _ => a) g κ u * observable w b d u := by
  have hi (w : Z → Bond V) :=
    (full_int (fun _ => a) hg κ w b d).const_mul (marks D b d κ w)
  have he (u : Field V) : fullWeight (fun _ => a) g κ u * (∏ z, sumObs D κ (b z) (d z) u) =
      ∑ w, marks D b d κ w * (fullWeight (fun _ => a) g κ u * observable w b d u) := by
    rw [sumObs_prod,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp_rw [he]
  refine ⟨integrable_finsetSum _ fun w _ => hi w,?_⟩
  rw [integral_finsetSum _ fun w _ => hi w]
  simp only [integral_const_mul]

theorem marked_series (a : ℝ) {g : ℝ} (hg : 0 < g) (κ : Bond V → ℝ)
    (D : Bond V → Prop) (b d : Z → Bit) :
    HasSum (avg a hg κ (fun _ e => marked D b d e))
      (∫ u, fullWeight (fun _ => a) g κ u * ∏ z, sumObs D κ (b z) (d z) u) := by
  rw [← hasSum_nat_add_iff' (Fintype.card Z), (sumObs_int a hg κ D b d).2]
  have he (i : ℕ) (hi : i ∈ Finset.range (Fintype.card Z)) :
      avg a hg κ (fun _ e => marked D b d e) i = 0 := by
    have : IsEmpty (Z ↪ Fin i) := ⟨fun l => (Finset.mem_range.mp hi).not_ge
      (by simpa using Fintype.card_le_of_injective l l.injective)⟩
    simp [avg,marked]
  rw [Finset.sum_eq_zero he,sub_zero]
  simp_rw [marked_order a hg]
  exact hasSum_sum fun w _ => (current_series (fun _ => a) hg κ w b d).mul_left (marks D b d κ w)

end
end ConformalQFT.Lattice.Uniqueness.Tangle
