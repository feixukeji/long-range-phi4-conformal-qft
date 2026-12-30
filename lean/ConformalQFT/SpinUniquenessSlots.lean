import ConformalQFT.SpinUniquenessCost
import Mathlib.Data.Fintype.CardEmbedding

/-! Inserting a fixed collection of labelled bonds in all possible slots
cancels exactly the factorials in the exponential series. -/

namespace ConformalQFT.Lattice.Uniqueness.Tangle
open MeasureTheory Set Filter Topology
noncomputable section
open scoped Classical
set_option maxHeartbeats 1500000
variable {V Z : Type} [Fintype Z] {n k : ℕ}

def slots (h : Fintype.card Z = k) (l : Z ↪ Fin (n+k)) : Z ⊕ Fin n ≃ Fin (n+k) :=
  let r : Z ≃ range l := Equiv.ofInjective l l.injective
  let t : Fin n ≃ {i // i ∉ range l} := Fintype.equivOfCardEq (by
    have hc := Fintype.card_congr (Equiv.sumCompl (· ∈ range l))
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_range,h] at hc
    rw [Fintype.card_fin]
    omega)
  (r.sumCongr t).trans (Equiv.sumCompl (· ∈ range l))

lemma slots_left (h : Fintype.card Z = k) (l : Z ↪ Fin (n+k)) (z : Z) :
    slots h l (.inl z) = l z := rfl

def freeSlots (h : Fintype.card Z = k) (l : Z ↪ Fin (n+k)) : Fin n ↪ Fin (n+k) :=
  ⟨fun y => slots h l (.inr y), fun _ _ he => Sum.inr.inj ((slots h l).injective he)⟩

lemma slots_cover (h : Fintype.card Z = k) (l : Z ↪ Fin (n+k)) (i : Fin (n+k)) :
    (∃ z, l z = i) ∨ ∃ y, freeSlots h l y = i := by
  obtain ⟨z|y,rfl⟩ := (slots h l).surjective i
  · exact Or.inl ⟨z,rfl⟩
  · exact Or.inr ⟨y,rfl⟩

def fill {X : Type} (h : Fintype.card Z = k) (l : Z ↪ Fin (n+k)) (w : Z → X)
    (e : Fin n → X) := Sum.elim w e ∘ (slots h l).symm

@[simp] lemma fill_left {X : Type} (h : Fintype.card Z = k) (l : Z ↪ Fin (n+k)) (w : Z → X)
    (e : Fin n → X) (z : Z) : fill h l w e (l z) = w z := by
  rw [← slots_left h,fill,Function.comp_apply,Equiv.symm_apply_apply]
  rfl

@[simp] lemma fill_right {X : Type} (h : Fintype.card Z = k) (l : Z ↪ Fin (n+k)) (w : Z → X)
    (e : Fin n → X) (y : Fin n) : fill h l w e (freeSlots h l y) = e y := by
  change fill h l w e (slots h l (.inr y)) = _
  simp [fill]

def slotEquiv {X : Type} (h : Fintype.card Z = k) (l : Z ↪ Fin (n+k)) :
    (Z → X) × (Fin n → X) ≃ (Fin (n+k) → X) where
  toFun p := fill h l p.1 p.2
  invFun f := (f ∘ l, f ∘ freeSlots h l)
  left_inv p := by ext <;> simp
  right_inv f := by
    ext i
    rcases slots_cover h l i with ⟨z,rfl⟩|⟨y,rfl⟩ <;> simp

lemma fill_prod {X : Type} {A : Type} [CommMonoid A] (h : Fintype.card Z = k)
    (l : Z ↪ Fin (n+k)) (w : Z → X) (e : Fin n → X) (F : X → A) :
    ∏ i, F (fill h l w e i) = (∏ z, F (w z)) * ∏ y, F (e y) := by
  rw [← (slots h l).prod_comp,Fintype.prod_sum_type]
  simp only [fill,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]

lemma slot_coeff (κ : Bond V → ℝ) (h : Fintype.card Z = k)
    (l : Z ↪ Fin (n+k)) (w : Z → Bond V) (e : Fin n → Bond V) :
    (Fintype.card (Z ↪ Fin (n+k)) : ℝ) * coeff κ (fill h l w e) =
    (∏ z, κ (w z)) * coeff κ e := by
  have hf : (n.factorial:ℝ) * (Fintype.card (Z ↪ Fin (n+k)):ℝ) = (n+k).factorial := by
    rw [Fintype.card_embedding_eq,Fintype.card_fin,h]
    exact_mod_cast (show n.factorial * (n+k).descFactorial k = (n+k).factorial by
      simpa only [Nat.add_sub_cancel] using Nat.factorial_mul_descFactorial
        (show k ≤ n+k by omega))
  rw [coeff,coeff,fill_prod]
  field_simp
  rw [← hf]
  ring

lemma slot_count (h : Fintype.card Z = k) (n : ℕ) : 0 < (Fintype.card (Z ↪ Fin (n+k)) : ℝ) := by
  rw [Fintype.card_embedding_eq,Fintype.card_fin,h,Nat.cast_pos]
  exact Nat.descFactorial_pos.mpr (by omega)

lemma slot_matching [Fintype V] [DecidableEq V] (h : Fintype.card Z = k) (w : Z → Bond V)
    (κ : Bond V → ℝ) (F : (Fin (n+k) → Bond V) → ℝ) :
    (∑ f, coeff κ f * (∑ l : Z ↪ Fin (n+k), if f ∘ l = w then F f else 0)) =
    ∑ l : Z ↪ Fin (n+k), ∑ e : Fin n → Bond V, coeff κ (fill h l w e) * F (fill h l w e) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← (slotEquiv (X := Bond V) h l).sum_comp,Fintype.sum_prod_type]
  have he (u : Z → Bond V) (e : Fin n → Bond V) :
      slotEquiv h l (u,e) ∘ l = u := funext fun _ => fill_left ..
  simp_rw [he,mul_ite,mul_zero]
  rw [Finset.sum_eq_single w]
  · simp [slotEquiv]
  · exact fun u _ hu => Finset.sum_eq_zero fun _ _ => if_neg hu
  · simp

lemma slot_inequality [Fintype V] [DecidableEq V] (h : Fintype.card Z = k) (w : Z → Bond V)
    {κ : Bond V → ℝ} (hk : 0 ≤ κ) (F : (Fin (n+k) → Bond V) → ℝ) (G : (Fin n → Bond V) → ℝ)
    (hb : ∀ (l : Z ↪ Fin (n+k)) e, G e ≤ F (fill h l w e)) :
    (∏ z, κ (w z)) * (∑ e, coeff κ e * G e) ≤
      ∑ f, coeff κ f * (∑ l : Z ↪ Fin (n+k), if f ∘ l = w then F f else 0) := by
  rw [slot_matching h]
  let d := (Fintype.card (Z ↪ Fin (n+k)) : ℝ)
  have hd : 0 < d := slot_count h n
  let U := (∏ z, κ (w z)) * ∑ e, coeff κ e * G e
  have he : U = ∑ _ : Z ↪ Fin (n+k), U / d := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact (mul_div_cancel₀ _ hd.ne').symm
  refine he.trans_le (Finset.sum_le_sum fun l _ => (div_le_iff₀' hd).mpr ?_)
  unfold U d
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [← mul_assoc,← mul_assoc,slot_coeff]
  exact mul_le_mul_of_nonneg_left (hb _ _) (mul_nonneg (Finset.prod_nonneg fun _ _ => hk _)
    (coeff_nn hk _))

end
end ConformalQFT.Lattice.Uniqueness.Tangle
