import ConformalQFT.SpinUniquenessCounts

/-! Integration of the fixed-order diagram identities. The positive
linear functional below is used only on summable series. -/

namespace ConformalQFT.Lattice.Uniqueness.Tangle
open MeasureTheory Set Filter Topology
noncomputable section
open scoped Classical
set_option maxHeartbeats 1500000

abbrev Test (V : Type) := ∀ (n : ℕ) (e : Fin n → Bond V), Wiring (Ends e) → ℝ
variable {V : Type} [Fintype V] [DecidableEq V] {a g : ℝ} {hg : 0 < g}
  {κ : Bond V → ℝ} {F G : Test V} {x y : ℝ}

def Sums (a : ℝ) {g : ℝ} (hg : 0 < g) (κ : Bond V → ℝ) (F : Test V) (x : ℝ) :=
  HasSum (avg a hg κ F) x

lemma Sums.add (hf : Sums a hg κ F x) (hh : Sums a hg κ G y) :
    Sums a hg κ (fun n e P => F n e P + G n e P) (x+y) := by
  unfold Sums at *
  refine (hf.add hh).congr_fun fun n => ?_
  simp only [avg,mul_add,Finset.sum_add_distrib]

lemma Sums.sub (hf : Sums a hg κ F x) (hh : Sums a hg κ G y) :
    Sums a hg κ (fun n e P => F n e P - G n e P) (x-y) := by
  unfold Sums at *
  refine (hf.sub hh).congr_fun fun n => ?_
  simp only [avg,mul_sub,Finset.sum_sub_distrib]

lemma Sums.mul (hf : Sums a hg κ F x) (r : ℝ) :
    Sums a hg κ (fun n e P => r * F n e P) (r*x) := by
  unfold Sums at *
  refine (hf.mul_left r).congr_fun fun n => ?_
  unfold avg
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [mul_left_comm, Finset.mul_sum _ _ r]
  exact congrArg (coeff κ e * ·) (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)

lemma Sums.div (hf : Sums a hg κ F x) (r : ℝ) :
    Sums a hg κ (fun n e P => F n e P / r) (x/r) := by
  simp only [div_eq_inv_mul]
  exact hf.mul _

lemma Sums.mono (hf : Sums a hg κ F x) (hh : Sums a hg κ G y) (hk : 0 ≤ κ)
    (hle : ∀ n e P, valid P → F n e P ≤ G n e P) : x ≤ y := by
  unfold Sums at *
  exact le_of_tendsto_of_tendsto hf.tendsto_sum_nat hh.tendsto_sum_nat
    (Eventually.of_forall fun _ => Finset.sum_le_sum fun n _ => avg_mono _ _ hk _ _ n (hle n))

def integralW (a g : ℝ) (κ : Bond V → ℝ) (U : Field V → ℝ) :=
  ∫ u, fullWeight (fun _ => a) g κ u * U u

def momentW (a g : ℝ) (κ : Bond V → ℝ) (D : Bond V → Prop) (k : ℕ) :=
  integralW a g κ (fun u => sumObs D κ 0 0 u ^ k)

lemma sums_const (a : ℝ) (hg : 0 < g) (κ : Bond V → ℝ) (x : ℝ) :
    Sums a hg κ (fun _ _ _ => x) (x * integralW a g κ 1) := by
  have h : Sums a hg κ (fun _ _ _ => 1) (∫ u, fullWeight (fun _ => a) g κ u) := avg_one _ _ _
  simpa only [integralW,Pi.one_apply,mul_one] using h.mul x

lemma sums_falling (a : ℝ) (hg : 0 < g) (κ : Bond V → ℝ) (D : Bond V → Prop) (k : ℕ) :
    Sums a hg κ (fun _ e _ => falling (select D e).card k) (momentW a g κ D k) := by
  have h := marked_series a hg κ D (0 : Fin k → Bit) 0
  have he (n : ℕ) (e : Fin n → Bond V) : marked D (0 : Fin k → Bit) 0 e =
      (fun _ => falling (select D e).card k) := funext (marked_zero D e k)
  simp only [he, Pi.zero_apply, Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  exact h

lemma sums_card (a : ℝ) (hg : 0 < g) (κ : Bond V → ℝ) (D : Bond V → Prop) :
    Sums a hg κ (fun _ e _ => (select D e).card) (momentW a g κ D 1) := by
  simpa only [falling_one] using sums_falling a hg κ D 1

lemma sums_sq (a : ℝ) (hg : 0 < g) (κ : Bond V → ℝ) (D : Bond V → Prop) :
    Sums a hg κ (fun _ e _ => ((select D e).card:ℝ)^2)
      (momentW a g κ D 2 + momentW a g κ D 1) := by
  simpa only [falling_two,sub_add_cancel] using
    (sums_falling a hg κ D 2).add (sums_card a hg κ D)

def fourthW (a g : ℝ) (κ : Bond V → ℝ) (D : Bond V → Prop) :=
  momentW a g κ D 4 + 6 * momentW a g κ D 3 + 7 * momentW a g κ D 2 + momentW a g κ D 1

lemma sums_fourth (a : ℝ) (hg : 0 < g) (κ : Bond V → ℝ) (D : Bond V → Prop) :
    Sums a hg κ (fun _ e _ => ((select D e).card:ℝ)^4) (fourthW a g κ D) := by
  have h := sums_falling a hg κ D
  simpa only [falling_four,fourthW] using (((h 4).add ((h 3).mul 6)).add ((h 2).mul 7)).add (h 1)

def forkW (a : ℝ) {g : ℝ} (hg : 0 < g) (κ : Bond V → ℝ) (B : Set V) :=
  ∑' n, avg a hg κ (fun _ _ P => ind (fork P B)) n

lemma sums_fork (a : ℝ) (hg : 0 < g) (hk : 0 ≤ κ) (B : Set V) :
    Sums a hg κ (fun _ _ P => ind (fork P B)) (forkW a hg κ B) := by
  refine Summable.hasSum (Summable.of_nonneg_of_le (fun n => Finset.sum_nonneg fun e _ =>
    mul_nonneg (coeff_nn hk _) (forkMass_bounds a hg e B).1) (fun n =>
      avg_mono a hg hk _ (fun _ _ _ => 1) n (fun _ _ _ => ind_le _)) (avg_one a hg κ).summable)

lemma sums_bridges (a : ℝ) (hg : 0 < g) (κ : Bond V → ℝ) (D : Bond V → Prop) :
    Sums a hg κ (fun _ e P => bridges P (select D e)) (integralW a g κ (sumObs D κ 1 0)) := by
  have h := marked_series a hg κ D (mark (0:Fin 1)) 0
  have he (n : ℕ) (e : Fin n → Bond V) : marked D (mark (0:Fin 1)) 0 e =
      (fun P => bridges P (select D e)) := funext (marked_one D e)
  simp only [he,Fin.prod_univ_one,show mark (0:Fin 1) 0 = 1 by simp [mark],Pi.zero_apply] at h
  exact h

lemma sums_energy (a : ℝ) (hg : 0 < g) (κ : Bond V → ℝ) (D : Bond V → Prop) :
    Sums a hg κ (fun _ e => marked D (mark (0:Fin 2) + mark 1) 0 e)
      (integralW a g κ (fun u => sumObs D κ 1 0 u ^ 2)) := by
  have h := marked_series a hg κ D (mark (0:Fin 2) + mark 1) 0
  have he : ∀ i : Fin 2, (mark 0 + mark 1 : Fin 2 → Bit) i = 1 := by intro i; fin_cases i <;> simp [mark]
  simp only [he,Pi.zero_apply,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  exact h

lemma sums_overlap (a : ℝ) (hg : 0 < g) (κ : Bond V → ℝ) (D : Bond V → Prop) :
    Sums a hg κ (fun _ e => marked D 0 (mark (0:Fin 2) + mark 1) e)
      (integralW a g κ (fun u => sumObs D κ 0 1 u ^ 2)) := by
  have h := marked_series a hg κ D 0 (mark (0:Fin 2) + mark 1)
  have he : ∀ i : Fin 2, (mark 0 + mark 1 : Fin 2 → Bit) i = 1 := by intro i; fin_cases i <;> simp [mark]
  simp only [he,Pi.zero_apply,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  exact h

lemma sums_mixed (a : ℝ) (hg : 0 < g) (κ : Bond V → ℝ) (D : Bond V → Prop) :
    Sums a hg κ (fun _ e => marked D (mark (0:Fin 3)) (mark 1 + mark 2) e)
      (integralW a g κ (fun u => sumObs D κ 1 0 u * sumObs D κ 0 1 u ^ 2)) := by
  have h := marked_series a hg κ D (mark (0:Fin 3)) (mark 1 + mark 2)
  have he (u : Field V) :
      (∏ i : Fin 3, sumObs D κ (mark 0 i) ((mark 1 + mark 2 : Fin 3 → Bit) i) u) =
      sumObs D κ 1 0 u * sumObs D κ 0 1 u ^ 2 := by
    simp [Fin.prod_univ_succ,mark,Pi.single_apply,sq]
  simp_rw [he] at h
  exact h

end
end ConformalQFT.Lattice.Uniqueness.Tangle
