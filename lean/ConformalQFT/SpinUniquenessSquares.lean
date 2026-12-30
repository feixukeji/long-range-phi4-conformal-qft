import ConformalQFT.SpinUniquenessScale

/-! Moment coordinates for the mean of the squares in a finite block.
`spread` is the second moment of the difference of the two block means. -/

namespace ConformalQFT.Lattice.Uniqueness
open MeasureTheory Set Filter Topology Griffiths SpinCompact
noncomputable section
set_option maxHeartbeats 1600000
variable {s g m h : ℝ} {π : State} {I : Type} [Fintype I]

def squares (x : I → Site) (σ : Spin) := ∑ i, σ (x i) ^ 2
def first (π : State) (x : I → Site) := (∫ σ, squares x σ ∂π) / Fintype.card I
def second (π : State) (x : I → Site) := (∫ σ, squares x σ ^ 2 ∂π) / (Fintype.card I:ℝ)^2
def diff (π ρ : State) (x : I → Site) := first π x - first ρ x
def spread (π ρ : State) (x : I → Site) :=
  second π x - 2 * first π x * first ρ x + second ρ x

lemma squares_cont (x : I → Site) : Continuous (squares x) :=
  continuous_finsetSum _ fun i _ => (continuous_apply (x i)).pow _

lemma squares_cont_sq (x : I → Site) : Continuous (fun σ => squares x σ ^ 2) :=
  (squares_cont x).pow 2

lemma squares_nn (x : I → Site) (σ : Spin) : 0 ≤ squares x σ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

def sqPair (x y : Site) (σ : Spin) := σ x ^ 2 * σ y ^ 2

lemma sqPair_eq (x y : Site) : sqPair x y = monomial ![x,x,y,y] := by
  funext σ
  simp [sqPair,monomial,Fin.prod_univ_succ,sq,mul_assoc]

lemma squares_sq (x : I → Site) (σ : Spin) :
    squares x σ ^ 2 = ∑ i, ∑ j, sqPair (x i) (x j) σ := by
  rw [squares,sq, Finset.sum_mul]
  simp only [Finset.mul_sum,sqPair]

def AllInt (π : State) := ∀ n : ℕ, ∀ x : Fin n → Site, Integrable (monomial x) π

lemma finite_all (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m h : ℝ) (E : Finset Site) :
    AllInt (finiteLaw s g m h E) := fun _ _ => law_integrable hs hg _ _ _ _

lemma exp_all [IsProbabilityMeasure π] {C : ℝ} (he : ExpBound π 1 C) : AllInt π :=
  fun _ x => (monomial_bound he x).integrable (monomial_continuous _)

lemma AllInt.power (hi : AllInt π) (x : Site) (k : ℕ) : Integrable (fun σ => σ x ^ k) π := by
  have he : (fun σ : Spin => σ x ^ k) = monomial (fun _ : Fin k => x) := by
    ext; simp [monomial]
  rw [he]; exact hi _ _

lemma AllInt.sqPair (hi : AllInt π) (x y : Site) : Integrable (sqPair x y) π := by
  rw [sqPair_eq]; exact hi _ _

lemma AllInt.block (hi : AllInt π) (x : I → Site) : Integrable (squares x) π :=
  integrable_finsetSum _ fun _ _ => hi.power _ 2

lemma AllInt.squares_sq (hi : AllInt π) (x : I → Site) :
    Integrable (fun σ => squares x σ ^ 2) π := by
  simp_rw [Uniqueness.squares_sq]
  exact integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => hi.sqPair _ _

lemma first_eq (hi : AllInt π) (x : I → Site) :
    first π x = (∑ i, ∫ σ, σ (x i) ^ 2 ∂π) / Fintype.card I := by
  unfold first squares
  rw [integral_finsetSum _ fun i _ => hi.power (x i) 2]

lemma second_eq (hi : AllInt π) (x : I → Site) :
    second π x = (∑ i, ∑ j, ∫ σ, sqPair (x i) (x j) σ ∂π) / (Fintype.card I:ℝ)^2 := by
  simp_rw [second,squares_sq]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi.sqPair (x i) (x j)]
  simp_rw [integral_finsetSum _ fun j _ => hi.sqPair _ (x j)]

def localSq (π : State) := ∫ σ, σ 0 ^ 2 ∂π

lemma shift_power (ht : ∀ a, MeasurePreserving (SpinTemper.shift a) π π) (x : Site) (k : ℕ) :
    (∫ σ, σ x ^ k ∂π) = ∫ σ, σ 0 ^ k ∂π := by
  have h := integral_map (μ := π) (ht x).measurable.aemeasurable
    (f := fun σ : Spin => σ 0 ^ k) (continuous_apply _ |>.pow k).aestronglyMeasurable
  rw [(ht x).map_eq] at h
  simpa only [SpinTemper.shift,zero_add] using h.symm

lemma stationary_first [Nonempty I] (hi : AllInt π)
    (ht : ∀ a, MeasurePreserving (SpinTemper.shift a) π π) (x : I → Site) :
    first π x = localSq π := by
  rw [first_eq hi]
  simp_rw [shift_power ht _ 2]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]
  rfl

namespace Tangle
open scoped Classical
variable {E : Finset Site}

lemma block_observable (x : I → Site) (B : Set E) (l : I ≃ B)
    (he : ∀ i, (l i).val.val = x i) (s h : ℝ) (u : Field E) :
    sumObs (diagonal B) (rates s h) 1 0 u =
      squares x (replace E 0 (duo u).1) - squares x (replace E 0 (duo u).2) := by
  rw [diagonal_obs,← l.sum_comp,squares,squares,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [difference,← he i,replace,dif_pos (l i).val.property,replace,dif_pos (l i).val.property,sq,sq]
  rfl

lemma block_int (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m h : ℝ) (E : Finset Site)
    (x : I → Site) :
    Integrable (fun t => squares x (replace E 0 t)) (specification s g m h E 0) ∧
      Integrable (fun t => squares x (replace E 0 t)^2) (specification s g m h E 0) := by
  have hi := finite_all hs hg m h E
  have ht := hi.block x
  have ht' := hi.squares_sq x
  rw [finiteLaw,integrable_map_measure (squares_cont x).aestronglyMeasurable
    (replace_measurable _).aemeasurable] at ht
  rw [finiteLaw,integrable_map_measure (squares_cont_sq x).aestronglyMeasurable
    (replace_measurable _).aemeasurable] at ht'
  exact ⟨ht,ht'⟩

lemma gap_formula (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m h : ℝ)
    (x : I → Site) (B : Set E) (l : I ≃ B) (he : ∀ i, (l i).val.val = x i) :
    gap s g m h B = diff (finiteLaw s g m h E) (finiteLaw s g m 0 E) x ∧
    gapSq s g m h B = spread (finiteLaw s g m h E) (finiteLaw s g m 0 E) x := by
  let X (t : Space E) := squares x (replace E 0 t)
  have hL := block_int hs hg m h E x
  have hR := block_int hs hg m 0 E x
  have hi := left_int hs hg hL.1
  have hj := right_int hs hg h hR.1
  have hi' := left_int hs hg hL.2
  have hj' := right_int hs hg h hR.2
  have hm := wint_product hs hg m h hL.1 hR.1
  have hN := Fintype.card_congr l
  have h1 (t : ℝ) : first (finiteLaw s g m t E) x =
      (∫ u, X u ∂specification s g m t E 0) / Fintype.card B := by
    rw [first,hN,finiteLaw,integral_map (replace_measurable _).aemeasurable
      (squares_cont x).aestronglyMeasurable]
  have h2 (t : ℝ) : second (finiteLaw s g m t E) x =
      (∫ u, X u ^ 2 ∂specification s g m t E 0) / (Fintype.card B:ℝ)^2 := by
    rw [second,hN,finiteLaw,integral_map (replace_measurable _).aemeasurable
      (squares_cont_sq x).aestronglyMeasurable]
  have hX : sumObs (diagonal B) (rates s h) 1 0 =
      fun u => X (duo u).1 - X (duo u).2 := funext (block_observable x B l he s h)
  constructor
  · rw [gap,hX,diff,h1,h1,← sub_div]
    congr 1
    exact (norm_sub hi hj).trans (congrArg₂ (· - ·) (norm_left hs hg m h X)
      (norm_right hs hg m h X))
  · have heq (u : Field E) : sumObs (diagonal B) (rates s h) 1 0 u ^ 2 =
        X (duo u).1 ^ 2 - 2 * (X (duo u).1 * X (duo u).2) + X (duo u).2 ^ 2 := by
      rw [hX]; ring
    rw [gapSq]
    simp_rw [heq]
    unfold X
    rw [norm_add (hi'.sub (hm.mul 2)) hj', norm_sub hi' (hm.mul 2),norm_mul,
      norm_left hs hg m h (fun u => X u ^ 2), norm_right hs hg m h (fun u => X u ^ 2),
      norm_product hs hg m h X X, spread,h1,h1,h2,h2]
    ring

end Tangle
end
end ConformalQFT.Lattice.Uniqueness
