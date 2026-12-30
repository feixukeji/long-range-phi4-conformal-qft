import ConformalQFT.SpinUniquenessInequality

/-! Sum of branch weights for disjoint blocks. Taking the field down to
zero first, and then the incident-edge cutoff to infinity, makes this
error negligible in the bulk. -/

namespace ConformalQFT.Lattice.Uniqueness.Tangle
open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {κ : Bond V → ℝ}
    {a g : ℝ} {hg : 0 < g} {M k : ℕ}

def external (e : Bond V) := e.2 = none

lemma sum_external (a : ℝ) (hg : 0 < g) (κ : Bond V → ℝ) :
    HasSum (avg a hg κ (fun _ e _ => (terminals e).card)) (momentW a g κ external 1) := by
  have h (n : ℕ) (e : Fin n → Bond V) : terminals e = select external e := by
    unfold terminals select external
    congr 1
  simp_rw [h]
  exact sums_card _ _ _ _

lemma sum_touch (a : ℝ) (hg : 0 < g) (κ : Bond V → ℝ) (B : Set V) :
    HasSum (avg a hg κ (fun _ e _ => (incident B e).card)) (momentW a g κ (touches B) 1) :=
  sums_card _ _ _ _

lemma joined_le_terminal (a : ℝ) (hg : 0 < g) (hk : 0 ≤ κ) (B : Set V) (n : ℕ) :
    joinedOrder a hg κ B n ≤ avg a hg κ (fun _ e _ => (terminals e).card) n := by
  simpa using joined_total a hg hk (fun _ : Unit => B)
    (fun i j hij => (hij (Subsingleton.elim ..)).elim) n

lemma joined_nn (a : ℝ) (hg : 0 < g) (hk : 0 ≤ κ) (B : Set V) (n : ℕ) :
    0 ≤ joinedOrder a hg κ B n :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (coeff_nn hk _) (joinedMass_nn ..)

lemma joined_summable (a : ℝ) (hg : 0 < g) (hk : 0 ≤ κ) (B : Set V) :
    Summable (joinedOrder a hg κ B) :=
  Summable.of_nonneg_of_le (joined_nn a hg hk B) (joined_le_terminal a hg hk B)
    (sum_external a hg κ).summable

lemma order_summable (a : ℝ) (hg : 0 < g) (hk : 0 ≤ κ) (B : Set V) (M : ℕ) :
    Summable (forkOrder a hg κ B M) := by
  refine Summable.of_nonneg_of_le (fun n => Finset.sum_nonneg fun e _ =>
    mul_nonneg (coeff_nn hk _) ?_) ?_ (avg_one a hg κ).summable
  · split
    · exact (forkMass_bounds ..).1
    · exact le_rfl
  intro n
  refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (coeff_nn hk _)
  simp only [mul_one]
  split
  · exact (forkMass_bounds ..).2
  · exact Finset.sum_nonneg fun _ _ => volumeWeight_nn _

lemma tail_sum (a : ℝ) (hg : 0 < g) (hk : 0 ≤ κ) (B : Set V) (hM : 0 < M) :
    forkW a hg κ B ≤ (∑' n, forkOrder a hg κ B M n) +
      momentW a g κ (touches B) 1 / M := by
  have h := (order_summable a hg hk B M).hasSum.add ((sum_touch a hg κ B).div_const (M:ℝ))
  have hf : HasSum _ _ := sums_fork a hg hk B
  exact le_of_tendsto_of_tendsto hf.tendsto_sum_nat h.tendsto_sum_nat
    (Eventually.of_forall fun _ => Finset.sum_le_sum fun _ _ => fork_tail a hg hk B hM _)

theorem disjoint_bound (a : ℝ) (hg : 0 < g) {M k : ℕ} (hm : 0 < M) :
    ∃ C > (0:ℝ), ∀ {V Z I : Type} [Fintype V] [DecidableEq V] [Fintype Z] [Nonempty Z]
      [Fintype I] {κ : Bond V → ℝ}, 0 ≤ κ → ∀ (x : I → V) (y : I → Z → V)
      (B : I → Set V) (c : ℝ), 0 < c → (∀ i, ∏ z, κ (star (x i) (y i) z) = c) →
      Fintype.card (Z × Bit) = k → (∀ i, Fintype.card (B i) ≤ M) → (∀ i, x i ∈ B i) →
      (∀ i z, y i z ∈ B i) → (∀ i v, v ∈ B i → v = x i ∨ ∃ z, y i z = v) →
      (Pairwise fun i j => Disjoint (B i) (B j)) →
      (∑ i, forkW a hg κ (B i)) ≤
        C/c * momentW a g κ external 1 + ∑ i, momentW a g κ (touches (B i)) 1 / M := by
  obtain ⟨C,hC,h⟩ := fork_le_joined a hg M k
  refine ⟨C,hC,?_⟩
  intro V Z I _ _ _ _ _ κ hk x y B c hc he hZ hB hx hy hcov hd
  have hl (i : I) : (∑' n, forkOrder a hg κ (B i) M n) ≤
      C/c * ∑' n, joinedOrder a hg κ (B i) n := by
    have ht := joined_summable a hg hk (B i)
    have h1 := (order_summable a hg hk (B i) M).mul_left c
    have h2 := ((summable_nat_add_iff k).mpr ht).mul_left C
    have hle := h1.tsum_le_tsum (fun n => by
      have hi := h hk (x i) (y i) (B i) hZ (hB i) (hx i) (hy i) (hcov i) n
      rw [he] at hi
      exact hi) h2
    rw [tsum_mul_left,tsum_mul_left] at hle
    rw [div_mul_eq_mul_div,le_div_iff₀' hc]
    refine hle.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    have ht' := ht.sum_add_tsum_nat_add k
    exact le_trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => joined_nn _ _ hk _ _))
      ht'.le
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => tail_sum a hg hk (B i) hm).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add_left ((Finset.sum_le_sum fun i _ => hl i).trans ?_) _
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ht := hasSum_sum (s := Finset.univ) fun i _ => (joined_summable a hg hk (B i)).hasSum
  exact le_of_tendsto_of_tendsto ht.tendsto_sum_nat (sum_external a hg κ).tendsto_sum_nat
    (Eventually.of_forall fun _ => Finset.sum_le_sum fun n _ => joined_total a hg hk B hd n)

end
end ConformalQFT.Lattice.Uniqueness.Tangle
