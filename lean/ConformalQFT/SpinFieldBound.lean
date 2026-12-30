import ConformalQFT.LatticeDefinitions
import ConformalPhi4.FieldBorel
import ConformalPhi4.Tight
import Mathlib.Analysis.PSeries

/-! From the graph-ball square bound to an absolutely summable weight and
a fixed Schwartz seminorm controlling the rescaled lattice sum. -/

open MeasureTheory ConformalPhi4
namespace ConformalQFT.Lattice.SpinField
open SchwartzSep Finset
noncomputable section

def Admissible (σ : Spin) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (∑ z ∈ ball n, (σ z)^2) ≤ C * (ball n).card

def weight (σ : Spin) (z : Site) := |σ z| / ((distance z:ℝ) + 1)^5

private lemma mem_of_distance {z : Site} {n : ℕ} (h : distance z ≤ n) : z ∈ ball n := by
  refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr ?_, h⟩
  have hi : (z i).natAbs ≤ distance z :=
    single_le_sum (f := fun i => (z i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
  omega

private lemma card_bound (n : ℕ) :
    ((ball (n+1)).card : ℝ) ≤ 27 * ((n:ℝ)+1)^3 := by
  have h := card_le_card (filter_subset (fun z => distance z ≤ n+1) (cube (n+1)))
  have he : (Icc (-((n+1:ℕ):ℤ)) ((n+1:ℕ):ℤ)).card = 2*(n+1)+1 := by
    rw [Int.card_Icc]; omega
  simp only [cube, Fintype.card_piFinset, he, prod_const, card_univ, Fintype.card_fin] at h
  calc
    _ ≤ (3 * ((n:ℝ)+1))^3 := by
      unfold ball cube
      exact_mod_cast h.trans (Nat.pow_le_pow_left (by omega : 2*(n+1)+1 ≤ 3*(n+1)) 3)
    _ = _ := by ring

private lemma shell_sum {σ : Spin} {C : ℝ}
    (h : ∀ n : ℕ, 1 ≤ n → (∑ z ∈ ball n, (σ z)^2) ≤ C * (ball n).card)
    (s : Finset Site) (n : ℕ) :
    ∑ z ∈ s with distance z = n, weight σ z ≤
      ((1 + |C|) * 27) * (((n:ℝ)+1)^2)⁻¹ := by
  let E := s.filter fun z => distance z = n
  have he : E ⊆ ball (n+1) := fun z hz =>
    mem_of_distance (by rw [(mem_filter.mp hz).2]; omega)
  have h₁ : ∑ z ∈ E, |σ z| ≤ ∑ z ∈ ball (n+1), (1 + (σ z)^2) := by
    refine (sum_le_sum_of_subset_of_nonneg he (fun z _ _ => abs_nonneg (σ z))).trans ?_
    exact sum_le_sum fun z _ => by nlinarith [sq_nonneg (|σ z| - 1), sq_abs (σ z)]
  have h₂ : ∑ z ∈ E, |σ z| ≤ (1 + |C|) * (27 * ((n:ℝ)+1)^3) := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at h₁
    refine h₁.trans ((add_le_add_right (h (n+1) (by omega)) _).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (card_bound n) (by positivity : 0 ≤ 1 + |C|))
    rw [add_mul, one_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) _
  calc
    _ = (∑ z ∈ E, |σ z|) / ((n:ℝ)+1)^5 := by
      rw [Finset.sum_div]
      exact sum_congr rfl fun z hz => by rw [weight, (mem_filter.mp hz).2]
    _ ≤ (1 + |C|) * (27 * ((n:ℝ)+1)^3) / ((n:ℝ)+1)^5 :=
      div_le_div_of_nonneg_right h₂ (by positivity)
    _ = _ := by field_simp

/-- Shell `n` is bounded using the ball of radius `n+1`, including at the origin. -/
theorem weight_summable {σ : Spin} (hσ : Admissible σ) : Summable (weight σ) := by
  obtain ⟨C,hC⟩ := hσ
  have h : Summable (fun n : ℕ => (((n:ℝ)+1)^2)⁻¹) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2:ℕ)))
  have hb := h.mul_left ((1 + |C|) * 27)
  refine summable_of_sum_le (fun z => by unfold weight; positivity)
    (c := ∑' n : ℕ, ((1+|C|)*27) * (((n:ℝ)+1)^2)⁻¹) fun s => ?_
  rw [← sum_fiberwise_of_maps_to (s := s) (t := s.image distance) (g := distance)
    (fun _ h => mem_image_of_mem _ h)]
  exact (sum_le_sum fun n _ => shell_sum hC s n).trans
    (hb.sum_le_tsum _ (fun n _ => by positivity))

lemma distance_le (z : Site) : (distance z : ℝ) ≤ 3 * ‖embed z‖ := by
  unfold distance
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _ : Fin 3, ‖embed z‖ := by
      refine sum_le_sum fun i _ => ?_
      have h : |(z i : ℝ)| ≤ ‖embed z‖ := PiLp.norm_apply_le (embed z) i
      rwa [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at h
    _ = _ := by simp

def factor (Δ Λ : ℝ) := Λ^(Δ-3) * (1 + 3*Λ)^5 * 2^5

def term (Δ Λ : ℝ) (σ : Spin) (f : Test) (z : Site) :=
  Λ^(Δ-3) * σ z * f (Λ⁻¹ • embed z)

lemma term_bound (Δ : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) (σ : Spin) (f : Test) (z : Site) :
    ‖term Δ Λ σ f z‖ ≤ weight σ z * (factor Δ Λ * P R3 5 f) := by
  let x := Λ⁻¹ • embed z
  have hx : Λ * ‖x‖ = ‖embed z‖ := by
    unfold x
    rw [norm_smul_of_nonneg (by positivity), ← mul_assoc, mul_inv_cancel₀ hΛ.ne', one_mul]
  have hd : (distance z : ℝ)+1 ≤ (1+3*Λ) * (1+‖x‖) := by
    nlinarith [distance_le z, norm_nonneg x]
  have h := WeakConv.P_decay 5 f x
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀' (by positivity)] at h
  have hf : |f x| ≤ (1+3*Λ)^5 * (2^5 * P R3 5 f) / ((distance z : ℝ)+1)^5 := by
    rw [le_div_iff₀' (by positivity)]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hd 5)
      (abs_nonneg _)).trans ?_
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  rw [term, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hΛ _)]
  refine (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ Λ^(Δ-3) * |σ z|)).trans_eq ?_
  unfold factor weight
  ring

theorem summable_bound (Δ : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) {σ : Spin} (hσ : Admissible σ)
    (f : Test) : Summable (term Δ Λ σ f) ∧
      ‖∑' z, term Δ Λ σ f z‖ ≤ ((∑' z, weight σ z) * factor Δ Λ) * P R3 5 f := by
  have hb := (weight_summable hσ).mul_right (factor Δ Λ * P R3 5 f)
  have h := Summable.of_norm_bounded hb (term_bound Δ hΛ σ f)
  refine ⟨h, (norm_tsum_le_tsum_norm h.norm).trans
    ((h.norm.tsum_le_tsum (term_bound Δ hΛ σ f) hb).trans_eq ?_)⟩
  rw [tsum_mul_right, mul_assoc]

end
end ConformalQFT.Lattice.SpinField
