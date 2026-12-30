import ConformalPhi4.Volume.Geometry
import Mathlib.Analysis.SpecificLimits.Normed

/-! Cost of discarding long polymers. A bound with one spare exponential
weight at each root pays for all roots of the torus, including the volume
factor. This estimate applies to arbitrary nonnegative majorants. -/
open Filter Topology Finset
namespace ConformalPhi4.Volume
noncomputable section
open Classical

variable {a L M : ℕ}

lemma period_tendsto (hL : 1 ≤ L) (M : ℕ) : Tendsto (period L M) atTop atTop :=
  tendsto_atTop_mono (f := id) (fun q => le_trans (by change q ≤ q + 3; omega)
    (period_ge hL M q)) tendsto_id

lemma root_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset (Finset ι)) (b : Finset ι → ℝ)
    (hne : ∀ X ∈ s, X.Nonempty) (hb : ∀ X ∈ s, 0 ≤ b X) {C : ℝ}
    (hc : ∀ x, ∑ X ∈ s.filter (fun X => x ∈ X), b X ≤ C) :
    ∑ X ∈ s, b X ≤ Fintype.card ι * C := by
  have hu : ∑ x, ∑ X ∈ s.filter (fun X => x ∈ X), b X ≤ Fintype.card ι * C := by
    refine (sum_le_sum (fun x _ => hc x)).trans_eq ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
  simp only [sum_filter] at hu
  rw [sum_comm] at hu
  refine le_trans (sum_le_sum ?_) hu
  intro X hX
  obtain ⟨x,hx⟩ := hne X hX
  exact le_trans (le_of_eq (if_pos hx).symm) (single_le_sum (f := fun i => if i ∈ X then b X else 0)
    (fun i _ => by split <;> [exact hb X hX; exact le_rfl]) (mem_univ x))

set_option maxHeartbeats 600000 in
theorem long_bound [NeZero a] (s : Finset (Finset (Site a))) (b : Finset (Site a) → ℝ)
    (hsize : ∀ X ∈ s, a ≤ X.card) (hb : ∀ X ∈ s, 0 ≤ b X) {C : ℝ}
    (hc : ∀ x, ∑ X ∈ s.filter (fun X => x ∈ X), 2^X.card * b X ≤ C) :
    ∑ X ∈ s, b X ≤ ((a:ℝ)^3 / 2^a) * C := by
  have h := root_sum s (fun X => 2^X.card * b X)
    (fun X hx => card_pos.mp ((NeZero.pos a).trans_le (hsize X hx)))
    (fun X hx => mul_nonneg (by positivity) (hb X hx)) hc
  rw [show Fintype.card (Site a) = a^3 by unfold Site; rw [Fintype.card_fun,ZMod.card,Fintype.card_fin],
    Nat.cast_pow] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm, mul_sum]
  exact (sum_le_sum (fun X hx => mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ one_le_two (hsize X hx)) (hb X hx))).trans h

theorem long_tendsto (hL : 1 ≤ L) (M : ℕ)
    (s : ∀ q, Finset (Finset (Site (period L M q))))
    (b : ∀ q, Finset (Site (period L M q)) → ℝ) {C : ℝ}
    (hsize : ∀ q, ∀ X ∈ s q, period L M q ≤ X.card)
    (hb : ∀ q, ∀ X ∈ s q, 0 ≤ b q X)
    (hc : ∀ q x, ∑ X ∈ (s q).filter (fun X => x ∈ X), 2^X.card * b q X ≤ C) :
    Tendsto (fun q => ∑ X ∈ s q, b q X) atTop (𝓝 0) := by
  have h := ((tendsto_pow_const_div_const_pow_of_one_lt 3 (one_lt_two : (1:ℝ) < 2)).comp
    (period_tendsto hL M)).mul_const C
  rw [zero_mul] at h
  refine squeeze_zero (fun q => sum_nonneg (hb q)) (fun q => ?_) h
  have : NeZero (period L M q) := ⟨(lt_of_lt_of_le (by omega) (period_ge hL M q)).ne'⟩
  exact long_bound _ _ (hsize q) (hb q) (hc q)

theorem winding_tendsto (hL : 1 ≤ L) (M : ℕ)
    (s : ∀ q, Finset (Finset (Site (period L M q))))
    (b : ∀ q, Finset (Site (period L M q)) → ℝ) {C : ℝ}
    (hw : ∀ q, ∀ X ∈ s q, Winding X)
    (hb : ∀ q, ∀ X ∈ s q, 0 ≤ b q X)
    (hc : ∀ q x, ∑ X ∈ (s q).filter (fun X => x ∈ X), 2^X.card * b q X ≤ C) :
    Tendsto (fun q => ∑ X ∈ s q, b q X) atTop (𝓝 0) :=
  long_tendsto hL M s b (fun q X hx => winding_size (hw q X hx)) hb hc

end
end ConformalPhi4.Volume
