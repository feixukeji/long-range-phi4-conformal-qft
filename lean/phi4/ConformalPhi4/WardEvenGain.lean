import ConformalPhi4.WardJetContraction

/-! The even Taylor gain on independent slots of a second or fourth
derivative. The affine approximation is needed only in degree two. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Projection
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 700000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk} {h t κ d s : ℝ}

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → ℂ}
  {p : Seminorm ℝ F} {q : Seminorm ℝ E} {T : E →L[ℝ] F} {b : ℝ}

def hess (f : F → ℂ) := fderiv ℝ (fderiv ℝ f) (0 : F)

lemma second_apply (f : F → ℂ) (v : Fin 2 → F) :
    iteratedFDeriv ℝ 2 f 0 v = hess f (v 0) (v 1) := by
  rw [iteratedFDeriv_succ_apply_right,iteratedFDeriv_one_apply]
  rfl

lemma second_sharp {x y : F} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : p x ≤ a) (hy : p y ≤ b) :
    ENNReal.ofReal ‖hess f x y‖ ≤ ENNReal.ofReal (a*b) * sharp p (iteratedFDeriv ℝ 2 f 0) := by
  have hu := sharp_scale p (iteratedFDeriv ℝ 2 f 0) (r := ![a,b])
    (by intro i; fin_cases i; exact ha; exact hb) ![x,y]
    (by intro i; fin_cases i; exact hx; exact hy)
  rw [second_apply,Fin.prod_univ_two] at hu
  exact hu

lemma cost_add {a b : ℂ} {u v : ℝ} {C : ℝ≥0∞} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : ENNReal.ofReal ‖a‖ ≤ ENNReal.ofReal u * C)
    (hb : ENNReal.ofReal ‖b‖ ≤ ENNReal.ofReal v * C) :
    ENNReal.ofReal ‖a+b‖ ≤ ENNReal.ofReal (u+v)*C := by
  refine (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),ENNReal.ofReal_add hu hv,add_mul]
  exact add_le_add ha hb

variable {P A : F → F} {δ ρ : ℝ}

lemma hess_split {x y : F}
    (h₁ : hess f (P x) (P y) = 0)
    (h₂ : hess f (P x) (A y) = 0)
    (h₃ : hess f (A x) (P y) = 0) :
    hess f x y = hess f (x-P x) (y-P y) + hess f (P x) (y-A y) + hess f (x-A x) (P y) := by
  simp only [map_sub,sub_apply,h₁,h₂,h₃]; ring

theorem second_gain (hs : 0 < s) (hδ : 0 < δ) (hρ : 0 < ρ)
    (hP : ∀ v, q v ≤ 1 → p (P (T v)) ≤ s)
    (hc : ∀ v, q v ≤ 1 → p (T v-P (T v)) ≤ δ)
    (ha : ∀ v, q v ≤ 1 → p (T v-A (T v)) ≤ ρ)
    (hz : ∀ x y, hess f (P x) (P y) = 0 ∧ hess f (P x) (A y) = 0 ∧ hess f (A x) (P y) = 0)
    (hb : δ*δ+s*ρ+ρ*s ≤ b) : Gain p q T f b 2 := by
  intro v hv
  obtain ⟨h₁,h₂,h₃⟩ := hz (T (v 0)) (T (v 1))
  rw [second_apply,hess_split h₁ h₂ h₃]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hb) zero_le)
  exact cost_add (by positivity) (by positivity)
    (cost_add (by positivity) (by positivity)
      (second_sharp hδ hδ (hc _ (hv 0)) (hc _ (hv 1)))
      (second_sharp hs hρ (hP _ (hv 0)) (ha _ (hv 1))))
    (second_sharp hρ hs (ha _ (hv 0)) (hP _ (hv 1)))

/-- Replace one argument at a time. The count of replaced slots is exact. -/
lemma replace_slots {j : ℕ} (D : F [×j]→L[ℝ] ℂ)
    (hs : 0 < s) (hδ : 0 < δ) (u v : Fin j → F)
    (hu : ∀ i, p (u i) ≤ s) (hv : ∀ i, p (v i) ≤ s)
    (hd : ∀ i, p (u i - v i) ≤ δ) (S : Finset (Fin j)) :
    ENNReal.ofReal ‖D (S.piecewise u v) - D v‖ ≤
      ENNReal.ofReal ((S.card:ℝ)*(δ*s^(j-1))) * sharp p D := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    let a := S.piecewise u v
    have he : (insert i S).piecewise u v = Function.update a i (u i) := by
      funext l; by_cases h : l = i <;> simp [h,a,piecewise]
    have he' : Function.update a i (v i) = a := by
      funext l; by_cases h : l = i <;> simp [h,a,piecewise,hi]
    have hR (l : Fin j) : 0 < Function.update (fun _ => s) i δ l := by
      by_cases h : l = i <;> simp [h,hδ,hs]
    have h₁ := sharp_scale p D hR (Function.update a i (u i-v i)) (by
      intro l
      by_cases h : l = i
      · simpa [h] using hd i
      · simp only [Function.update_of_ne h,a,piecewise]
        split; exact hu _; exact hv _)
    have hp : (∏ l, Function.update (fun _ => s) i δ l) = δ*s^(j-1) := by
      rw [← mul_prod_erase _ _ (mem_univ i),Function.update_self]
      have hp' : (∏ l ∈ univ.erase i, Function.update (fun _ => s) i δ l) =
          ∏ _l ∈ univ.erase i, s := prod_congr rfl fun l hl =>
        Function.update_of_ne (mem_erase.mp hl).1 _ _
      rw [hp',prod_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    rw [hp,D.map_update_sub,he'] at h₁
    rw [he,← sub_add_sub_cancel _ (D a) (D v),card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm]
    exact cost_add (by positivity) (by positivity) ih h₁

theorem fourth_gain (hs : 0 < s) (hδ : 0 < δ)
    (ht : ∀ v, q v ≤ 1 → p (T v) ≤ s)
    (hP : ∀ v, q v ≤ 1 → p (P (T v)) ≤ s)
    (hc : ∀ v, q v ≤ 1 → p (T v-P (T v)) ≤ δ)
    (hz : ∀ w : Fin 4 → F, iteratedFDeriv ℝ 4 f 0 (fun i => P (w i)) = 0)
    (hb : 4*(δ*s^3) ≤ b) : Gain p q T f b 4 := by
  intro v hv
  have h := replace_slots (iteratedFDeriv ℝ 4 f 0) hs hδ (fun i => T (v i)) (fun i => P (T (v i)))
    (fun i => ht _ (hv i)) (fun i => hP _ (hv i)) (fun i => hc _ (hv i)) univ
  simp only [piecewise_univ,hz (fun i => T (v i)),sub_zero,card_univ,Fintype.card_fin,Nat.cast_ofNat] at h
  exact h.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hb) zero_le)

theorem even_gain (hf : ContDiff ℝ 9 f) (he : ∀ x, f (-x) = f x) (hz : f 0 = 0)
    (hs : 0 < s) (hs' : s ≤ 1) (hc : ∀ v, q v ≤ 1 → p (T v) ≤ s)
    (hb : s^6 ≤ b) (h₂ : Gain p q T f b 2) (h₄ : Gain p q T f b 4)
    (j : ℕ) (hj : j ≤ 9) : Gain p q T f b j := by
  by_cases hn : 6 ≤ j
  · exact high_gain hs hs' hc hn hb
  by_cases h : j = 0
  · subst j
    exact gain_zero (vanish_of_constant (n := 1) hf hz (.inl rfl) 0 (by decide))
  by_cases h' : j = 2
  · subst j; exact h₂
  by_cases h'' : j = 4
  · subst j; exact h₄
  refine gain_zero (parity_zero hf hj fun x => ?_)
  rcases (by omega : j = 1 ∨ j = 3 ∨ j = 5) with rfl|rfl|rfl <;> norm_num [he]

end
end ConformalPhi4.BMS.Projection
