import ConformalQFT.SpinUniquenessQuartic
import Mathlib.Logic.Equiv.Fin.Rotate

/-! A lower bound from any prescribed pairing in the angular recursion.
Pairing the original ports with a cycle of auxiliary quartic vertices
forces them all into one block. -/

namespace ConformalQFT.Lattice.Uniqueness.Tangle
open MeasureTheory Set Filter Topology
noncomputable section
open scoped Classical
set_option maxHeartbeats 1300000

variable {R ι : Type} [Ring R] [Fintype R]

theorem pairing_bound (S : Finset ι) (c : ι → R →+* Bit) (P H : Subring R)
    (τ : ι → ι) (ht : Function.Involutive τ) (hn : ∀ i, τ i ≠ i)
    (hs : ∀ i ∈ S, τ i ∈ S)
    (he : ∀ r, r ∈ H ↔ r ∈ P ∧ ∀ i ∈ S, c i r = c (τ i) r) :
    ∃ K : Plane → ℝ, Continuous K ∧ (∀ v, 0 ≤ K v) ∧ (∀ v, 0 < radiusSq v → 0 < K v) ∧
      ∀ f, Tests P S c f → ∀ v, K v * (∑ r ∈ colors H, f r) ≤
        ∑ r ∈ colors P, f r * angular v S (fun i => c i r) := by
  induction S using Finset.strongInductionOn generalizing P with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · have heq : H = P := by ext; simp [he]
      subst H
      refine ⟨fun _ => 2*Real.pi,continuous_const,fun _ => by positivity,
        fun _ _ => by positivity,fun f _ v => ?_⟩
      simp only [angular, Finset.prod_empty, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul,one_mul,← Finset.sum_mul,mul_comm (2 * Real.pi), le_refl]
    have hj : τ i ∈ S.erase i := Finset.mem_erase.mpr ⟨hn i,hs i hi⟩
    let T := (S.erase i).erase (τ i)
    let Q := P ⊓ (c i).eqLocus (c (τ i))
    have ht' : ∀ j ∈ T, τ j ∈ T := by
      intro j hj
      obtain ⟨hji,hj',hj⟩ := (show j ≠ τ i ∧ j ≠ i ∧ j ∈ S by simpa [T] using hj)
      refine Finset.mem_erase.mpr ⟨mt ht.injective.eq_iff.mp hj',Finset.mem_erase.mpr ⟨?_,hs _ hj⟩⟩
      exact fun h => hji ((ht j).symm.trans (congrArg τ h))
    have he' : ∀ r, r ∈ H ↔ r ∈ Q ∧ ∀ j ∈ T, c j r = c (τ j) r := by
      intro r
      rw [he]
      constructor
      · exact fun ⟨hp,ha⟩ => ⟨⟨hp,ha i hi⟩,fun j hj =>
          ha j (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj))⟩
      rintro ⟨⟨hp,hij⟩,ha⟩
      change c i r = c (τ i) r at hij
      refine ⟨hp,fun j h => ?_⟩
      by_cases hi' : j = i
      · rwa [hi']
      by_cases hj' : j = τ i
      · rw [hj', ht i,hij]
      exact ha j (Finset.mem_erase.mpr ⟨hj',Finset.mem_erase.mpr ⟨hi',h⟩⟩)
    obtain ⟨K,hK,h0,hp,hb⟩ := ih T
      (lt_of_le_of_lt (Finset.erase_subset _ _) (Finset.erase_ssubset hi)) Q ht' he'
    have hcard : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i,hi⟩)
    refine ⟨fun v => radiusSq v * K v / S.card,by unfold radiusSq; fun_prop,
      fun v => div_nonneg (mul_nonneg (radiusSq_nn _) (h0 v)) hcard.le,
      fun v hv => div_pos (mul_pos hv (hp v hv)) hcard,fun f hf v => ?_⟩
    rw [div_mul_eq_mul_div,div_le_iff₀' hcard,angular_sum_rec v P S c f i hi,mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hb f (hf.pair hi hj) v).trans ?_) (radiusSq_nn _)
    exact Finset.single_le_sum (f := fun j =>
      ∑ r ∈ colors (P ⊓ (c i).eqLocus (c j)), f r *
        angular v ((S.erase i).erase j) (fun k => c k r))
      (fun j h => angular_nonneg _ _ _ _ _ (hf.pair hi h)) hj

variable {n : ℕ}

def cyclePair (e : ι ≃ Fin n × Fin 2) :
    ι ⊕ (Fin n × Fin 4) → ι ⊕ (Fin n × Fin 4)
  | .inl i => .inr ((e i).1, (e i).2.castLE (by decide))
  | .inr (i,j) => ![Sum.inl (e.symm (i,0)), Sum.inl (e.symm (i,1)),
      Sum.inr (finRotate n i,3), Sum.inr ((finRotate n).symm i,2)] j

lemma cycle_pair_left (e : ι ≃ Fin n × Fin 2) (i : Fin n) (j : Fin 2) :
    cyclePair e (.inl (e.symm (i,j))) = .inr (i,j.castLE (by decide)) := by
  simp [cyclePair]

lemma cycle_involution (e : ι ≃ Fin n × Fin 2) : Function.Involutive (cyclePair e) := by
  rintro (i|⟨i,j⟩)
  · obtain ⟨⟨i,j⟩,rfl⟩ := e.symm.surjective i
    rw [cycle_pair_left]
    fin_cases j <;> rfl
  · fin_cases j
    · exact cycle_pair_left e i 0
    · exact cycle_pair_left e i 1
    · change Sum.inr ((finRotate n).symm (finRotate n i),(2:Fin 4)) = _
      rw [Equiv.symm_apply_apply]
      rfl
    · change Sum.inr (finRotate n ((finRotate n).symm i),(3:Fin 4)) = _
      rw [Equiv.apply_symm_apply]
      rfl

lemma cycle_ne (e : ι ≃ Fin n × Fin 2) (i) : cyclePair e i ≠ i := by
  rcases i with i|⟨i,j⟩
  · simp [cyclePair]
  fin_cases j <;> simp [cyclePair]

lemma rotate_constant (u : Fin n → Bit) (hu : ∀ i, u i = u (finRotate n i)) (i j : Fin n) :
    u i = u j := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    have h (k : ℕ) (hk : k < n+1) : u ⟨k,hk⟩ = u 0 := by
      induction k with
      | zero => rfl
      | succ k ih =>
        have hl : k < n := by omega
        rw [← finRotate_of_lt hl,← hu]
        exact ih _
    exact (h i i.isLt).trans (h j j.isLt).symm

def ev (ι : Type) (i : ι) : (ι → Bit) →+* Bit := Pi.evalRingHom (fun _ => Bit) i

lemma cycle_condition (e : ι ≃ Fin n × Fin 2) (r : (ι → Bit) × (Fin n → Bit)) :
    (∀ i, extra (ev ι) n i r = extra (ev ι) n (cyclePair e i) r) ↔
      (∀ i j, r.1 i = r.1 j) ∧ (∀ i j, r.1 i = r.2 j) := by
  constructor
  · intro h
    have hi (i : ι) : r.1 i = r.2 (e i).1 := h (.inl i)
    have hj (i : Fin n) : r.2 i = r.2 (finRotate n i) := h (.inr (i,2))
    have ha (i : ι) (j : Fin n) : r.1 i = r.2 j := (hi i).trans (rotate_constant _ hj _ _)
    exact ⟨fun i j => (ha i (e j).1).trans (hi j).symm,ha⟩
  · rintro ⟨_,h⟩ (i|⟨i,j⟩)
    · exact h i _
    have hu (i j : Fin n) : r.2 i = r.2 j :=
      (h (e.symm (i,0)) i).symm.trans (h _ j)
    fin_cases j
    · exact (h _ _).symm
    · exact (h _ _).symm
    · exact hu _ _
    · exact hu _ _

end
end ConformalQFT.Lattice.Uniqueness.Tangle
