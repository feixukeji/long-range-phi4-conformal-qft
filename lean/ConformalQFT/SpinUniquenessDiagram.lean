import ConformalQFT.SpinUniquenessKernel

/-! The weight of a finite wired diagram, including the number of free
colorings. Twisted spin integrals are exact signed sums over this law. -/

namespace ConformalQFT.Lattice.Uniqueness.Tangle
open MeasureTheory Set Filter Topology
open private expand from ConformalQFT.SpinUniquenessGraph
noncomputable section
open scoped Classical
set_option maxHeartbeats 1500000
variable {V Y : Type} [Fintype V] [Fintype Y] [DecidableEq V] [DecidableEq Y]
  {e : Y → Bond V} {a g : ℝ} {hg : 0 < g}

abbrev Diagram (a : ℝ) {g : ℝ} (hg : 0 < g) (e : Y → Bond V) :=
  ∀ v : V, Choice a hg (Ends e v)

abbrev wiring (q : Diagram a hg e) : Wiring (Ends e) := fun v => chosen (q v)
def price (q : Diagram a hg e) := ∏ v, charge (q v)
def mult (P : Wiring (Ends e)) := count (agrees P) (coloring e)
def volumeWeight (q : Diagram a hg e) := price q * mult (wiring q)

omit [Fintype V] [DecidableEq Y] in
lemma wiring_valid (q : Diagram a hg e) : valid (wiring q) := fun v => chosen_even (q v)

omit [DecidableEq Y] in
lemma price_nn (q : Diagram a hg e) : 0 ≤ price q :=
  Finset.prod_nonneg fun _ _ => charge_nn _

omit [Fintype V] [DecidableEq V] in
lemma mult_eq (P : Wiring (Ends e)) : mult P = ((colors (wire P univ)).card : ℝ) := by
  have he : colors (wire P univ) =
      Finset.univ.filter (fun u => agrees P (coloring e u)) := by ext; simp [mem_full]
  rw [he,← Nat.smul_one_eq_cast,← Finset.sum_const, Finset.sum_filter]
  rfl

lemma volumeWeight_nn (q : Diagram a hg e) : 0 ≤ volumeWeight q := by
  rw [volumeWeight,mult_eq]
  exact mul_nonneg (price_nn _) (Nat.cast_nonneg _)

omit [Fintype Y] [DecidableEq Y] in
private lemma local_product (a : ℝ) {g : ℝ} (hg : 0 < g)
    {I : V → Type} [∀ v, Fintype (I v)] {X : Type} [Fintype X] (c : X → Label I)
    (F : X → ℝ) :
    (∑ x, F x * ∏ v, vertex a g (c x v)) =
      ∑ q : ∀ v, Choice a hg (I v), (∏ v, charge (q v)) *
        ∑ x, if agrees (fun v => chosen (q v)) (c x) then F x else 0 := by
  simp_rw [chosen_formula a hg]
  refine (expand (J := fun v => Choice a hg (I v)) (fun _ => charge)
    (fun v j x => compatible (chosen j) (c x v)) F).trans ?_
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext
  simp

theorem score_integral (a : ℝ) {g : ℝ} (hg : 0 < g)
    (e : Y → Bond V) (b d : Y → Bit) :
    (∫ u, weight (fun _ => a) g u * observable e b d u) =
      ∑ q : Diagram a hg e, volumeWeight q * score (wiring q) b d := by
  refine (fixed_integral (fun _ => a) hg e b d).2.trans ?_
  refine (local_product a hg (fun x => coloring e x + twist e b) (fun x => sign (parity d x))).trans ?_
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [volumeWeight,mul_assoc,score,mult,← trace_value]
  rfl

omit [Fintype V] [DecidableEq V] [DecidableEq Y] in
lemma score_zero (P : Wiring (Ends e)) : score P 0 0 = 1 := by
  rw [score,parity_zero,twist_zero,value_origin,if_pos (show closed P (coloring e) 0 from
    fun _ _ => rfl)]

omit [Fintype V] [DecidableEq V] [DecidableEq Y] in
lemma score_abs (P : Wiring (Ends e)) (b d : Y → Bit) : |score P b d| ≤ 1 := by
  unfold score value
  split
  · split <;> norm_num
  next hn =>
    have h : ¬separates P (coloring e) (twist e b) (parity d) :=
      fun ⟨h,x,hx,_⟩ => hn ⟨⟨x,hx⟩,h⟩
    rw [if_neg h]
    norm_num

lemma diagram_total (a : ℝ) {g : ℝ} (hg : 0 < g) (e : Y → Bond V) :
    (∑ q : Diagram a hg e, volumeWeight q) =
      ∫ u, weight (fun _ => a) g u * observable e 0 0 u := by
  rw [score_integral a hg]
  simp only [score_zero,mul_one]

def avg (a : ℝ) {g : ℝ} (hg : 0 < g) (κ : Bond V → ℝ)
    (F : ∀ (n : ℕ) (e : Fin n → Bond V), Wiring (Ends e) → ℝ) (n : ℕ) :=
  ∑ e : Fin n → Bond V, coeff κ e * ∑ q : Diagram a hg e, volumeWeight q * F n e (wiring q)

lemma avg_mono (a : ℝ) {g : ℝ} (hg : 0 < g) {κ : Bond V → ℝ} (hk : 0 ≤ κ)
    (F G : ∀ (n : ℕ) (e : Fin n → Bond V), Wiring (Ends e) → ℝ) (n : ℕ)
    (hle : ∀ (e : Fin n → Bond V) (P : Wiring (Ends e)), valid P → F n e P ≤ G n e P) :
    avg a hg κ F n ≤ avg a hg κ G n :=
  Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hle e _ (wiring_valid q))
      (volumeWeight_nn q)) (coeff_nn hk _)

lemma avg_one (a : ℝ) {g : ℝ} (hg : 0 < g) (κ : Bond V → ℝ) :
    HasSum (avg a hg κ (fun _ _ _ => 1)) (∫ u, fullWeight (fun _ => a) g κ u) := by
  have ht := current_series (fun _ => a) hg κ (fun i : Fin 0 => i.elim0) 0 0
  simp only [show observable (V := V) (fun i : Fin 0 => i.elim0) 0 0 = fun _ => 1 by
    funext u; simp [observable],mul_one] at ht
  refine ht.congr_fun fun n => ?_
  simp only [sumTerm,avg,show observable (V := V) (fun i : Fin 0 => i.elim0) 0 0 = fun _ => 1 by
    funext u; simp [observable],mul_one,one_mul,diagram_total]

end
end ConformalQFT.Lattice.Uniqueness.Tangle
