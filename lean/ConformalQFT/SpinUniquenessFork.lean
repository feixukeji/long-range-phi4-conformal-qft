import ConformalQFT.SpinUniquenessStar

/-! Controlling the branch term by terminal edges and the tail of the
incident-edge count, at every order of the series. -/

namespace ConformalQFT.Lattice.Uniqueness.Tangle
open MeasureTheory Set Filter Topology
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

def forkOrder {V : Type} [Fintype V] [DecidableEq V] (a : ℝ) {g : ℝ} (hg : 0 < g)
    (κ : Bond V → ℝ) (B : Set V) (M n : ℕ) :=
  ∑ e : Fin n → Bond V, coeff κ e *
    (if (incident B e).card ≤ M then forkMass a hg e B else 0)

def joinedOrder {V : Type} [Fintype V] [DecidableEq V] (a : ℝ) {g : ℝ} (hg : 0 < g)
    (κ : Bond V → ℝ) (B : Set V) (n : ℕ) :=
  ∑ e : Fin n → Bond V, coeff κ e * joinedMass a hg e B

theorem fork_le_joined (a : ℝ) {g : ℝ} (hg : 0 < g) (M k : ℕ) :
    ∃ C > (0:ℝ), ∀ {V Z : Type} [Fintype V] [DecidableEq V] [Fintype Z] [Nonempty Z]
      {κ : Bond V → ℝ} (_ : 0 ≤ κ) (x : V) (y : Z → V) (B : Set V),
      Fintype.card (Z × Bit) = k → Fintype.card B ≤ M → x ∈ B → (∀ z, y z ∈ B) →
      (∀ v ∈ B, v = x ∨ ∃ z, y z = v) → ∀ n : ℕ,
      (∏ z, κ (star x y z)) * forkOrder a hg κ B M n ≤ C * joinedOrder a hg κ B (n+k) := by
  obtain ⟨D,hD,hins⟩ := insertion_bound a hg (M+k+1)
  let L := M+k+1
  refine ⟨(L:ℝ)^k * D,by unfold L; positivity,?_⟩
  intro V Z _ _ _ _ κ hk x y B h hB hx hy hcover n
  let F (f : Fin (n+k) → Bond V) := if (incident B f).card ≤ L then D * joinedMass a hg f B else 0
  let G (e : Fin n → Bond V) := if (incident B e).card ≤ M then forkMass a hg e B else 0
  have hi (l : Z × Bit ↪ Fin (n+k)) (e : Fin n → Bond V) :
      G e ≤ F (fill h l (star x y) e) := by
    let f := fill h l (star x y) e
    by_cases he : (incident B e).card ≤ M
    · have hf : (incident B f).card ≤ L :=
        (fill_incident h l (star x y) e B).trans (by unfold L; omega)
      rw [show G e = _ from if_pos he,show F f = _ from if_pos hf]
      exact hins (freeSlots h l) (fill_right h l _ _) (fun _ => fill_inside hx hy)
        (hB.trans (by omega)) (he.trans (by omega)) hf (fun v _ => star_even h l e x y v)
        (star_collapse h l e hx hcover)
    rw [show G e = 0 from if_neg he]
    unfold F
    split
    · exact mul_nonneg hD.le (joinedMass_nn ..)
    · exact le_rfl
  refine (slot_inequality h (star x y) hk F G hi).trans ?_
  rw [joinedOrder,Finset.mul_sum]
  refine Finset.sum_le_sum fun f _ => ?_
  rw [mul_left_comm ((L:ℝ)^k * D)]
  refine mul_le_mul_of_nonneg_left ?_ (coeff_nn hk f)
  rw [mul_assoc]
  exact matching_sum h (star x y) (fun _ => Or.inl hx) f L
    (mul_nonneg hD.le (joinedMass_nn a hg f B))

variable {V Y I : Type} [Fintype V] [DecidableEq V] [Fintype Y] [DecidableEq Y]
  [Fintype I] {a g : ℝ} {hg : 0 < g} {κ : Bond V → ℝ}

lemma sum_joined (a : ℝ) (hg : 0 < g) (e : Y → Bond V) (B : I → Set V)
    (hd : Pairwise fun i j => Disjoint (B i) (B j)) :
    (∑ i, joinedMass a hg e (B i)) ≤
      ∑ q : Diagram a hg e, volumeWeight q * (terminals e).card := by
  unfold joinedMass
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun q _ => ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (volumeWeight_nn _)
  let J := Finset.univ.filter (fun i => joined (wiring q) (B i))
  have he (i : J) := (Finset.mem_filter.mp i.property).2
  have ht := forks_le_terminals (wiring_valid q) (fun i : J => B i.val)
    (fun _ _ h => hd (mt Subtype.ext h)) (fun i => (he i).1) (fun i => (he i).2)
  rw [Fintype.card_coe] at ht
  simp only [ind,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr ht

lemma joined_total (a : ℝ) (hg : 0 < g) (hk : 0 ≤ κ) (B : I → Set V)
    (hd : Pairwise fun i j => Disjoint (B i) (B j)) (n : ℕ) :
    (∑ i, joinedOrder a hg κ (B i) n) ≤
      avg a hg κ (fun _ e _ => (terminals e).card) n := by
  unfold joinedOrder avg
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun e _ => by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_joined a hg e B hd) (coeff_nn hk _)

lemma fork_tail (a : ℝ) (hg : 0 < g) (hk : 0 ≤ κ) (B : Set V)
    {M : ℕ} (hm : 0 < M) (n : ℕ) :
    avg a hg κ (fun _ _ P => ind (fork P B)) n ≤
      forkOrder a hg κ B M n + avg a hg κ (fun _ e _ => (incident B e).card) n / M := by
  unfold avg forkOrder
  rw [Finset.sum_div,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [mul_div_assoc,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (coeff_nn hk _)
  have hm' : 0 < (M:ℝ) := by positivity
  by_cases he : (incident B e).card ≤ M
  · rw [if_pos he]
    exact le_add_of_nonneg_right (div_nonneg (Finset.sum_nonneg fun q _ =>
      mul_nonneg (volumeWeight_nn _) (Nat.cast_nonneg _)) hm'.le)
  rw [if_neg he,zero_add,← Finset.sum_mul,le_div_iff₀ hm']
  exact mul_le_mul (forkMass_bounds a hg e B).2 (Nat.cast_le.mpr (le_of_not_ge he))
    hm'.le (Finset.sum_nonneg fun _ _ => volumeWeight_nn _)

end
end ConformalQFT.Lattice.Uniqueness.Tangle
