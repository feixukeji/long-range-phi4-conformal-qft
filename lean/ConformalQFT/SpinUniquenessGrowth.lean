import ConformalQFT.SpinUniquenessOrder

/-! Polynomial envelopes for exterior fields. The exponent `3/2` follows
directly from temperedness. The weights of lower degree will be used after
single-site resampling. -/

namespace ConformalQFT.Lattice.Uniqueness
open MeasureTheory Set Filter Topology Griffiths Spec
open private SpinField.mem_of_distance SpinField.card_bound from ConformalQFT.SpinFieldBound
noncomputable section
variable {s p : ℝ}

def w (p : ℝ) (x : Site) := (1 + (distance x : ℝ)) ^ p

def Growth (p : ℝ) (σ : Spin) := ∃ K ≥ (1:ℝ), ∀ x, |σ x| ≤ K * w p x

lemma w_pos (p : ℝ) (x : Site) : 0 < w p x := by unfold w; positivity

lemma w_one (hp : 0 ≤ p) (x : Site) : 1 ≤ w p x :=
  Real.one_le_rpow (le_add_of_nonneg_right (Nat.cast_nonneg _)) hp

lemma w_mono {q : ℝ} (h : p ≤ q) (x : Site) : w p x ≤ w q x :=
  Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (Nat.cast_nonneg _)) h

lemma w_sq (p : ℝ) (x : Site) : w p x ^ 2 = w (2*p) x := by
  unfold w
  rw [← Real.rpow_mul_natCast (by positivity),Nat.cast_ofNat,mul_comm p]

lemma dist_tri (x y : Site) : distance y ≤ distance x + distance (x-y) := by
  unfold distance
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Pi.sub_apply]
  omega

lemma w_tri (hp : 0 ≤ p) (x y : Site) : w p y ≤ w p x * w p (x-y) := by
  unfold w
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ hp
  have h : (distance y : ℝ) ≤ distance x + (distance (x-y) : ℝ) := by exact_mod_cast dist_tri x y
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (distance x))
    (Nat.cast_nonneg (α := ℝ) (distance (x-y)))]

lemma basic_range (hs : s ∈ Ioo (3/4:ℝ) 1) : s ∈ Ioo (0:ℝ) 1 :=
  ⟨by linarith [hs.1], hs.2⟩

lemma coupling_nn (hs : s ∈ Ioo (3/4:ℝ) 1) (z : Site) : 0 ≤ coupling s z := by
  by_cases hz : z = 0
  · simp [hz,coupling]
  exact ((ferromagnetic (basic_range hs)).1 z hz).le

def weightedJ (s p : ℝ) (z : Site) := coupling s z * w p z

lemma weightedJ_nn (hs : s ∈ Ioo (3/4:ℝ) 1) (p : ℝ) (z : Site) : 0 ≤ weightedJ s p z :=
  mul_nonneg (coupling_nn hs z) (w_pos _ _).le

lemma summableJ (hs : s ∈ Ioo (3/4:ℝ) 1) (hp : p ≤ 3/2) : Summable (weightedJ s p) :=
  Summable.of_nonneg_of_le (weightedJ_nn hs p)
    (fun z => mul_le_mul_of_nonneg_left (w_mono hp z) (coupling_nn hs z)) (coupling_moment hs)

lemma outside_le (hs : s ∈ Ioo (3/4:ℝ) 1) (hp : 0 ≤ p)
    {σ : Spin} {K : ℝ} (hK : 0 ≤ K) (hb : ∀ z, |σ z| ≤ K * w p z)
    (E : Finset Site) (x y : Site) :
    ‖outside s E σ x y‖ ≤ K * w p x * weightedJ s p (x-y) := by
  by_cases hy : y ∈ E
  · rw [outside,if_pos hy,norm_zero]
    exact mul_nonneg (mul_nonneg hK (w_pos _ _).le) (weightedJ_nn hs _ _)
  rw [outside,if_neg hy,Real.norm_eq_abs,abs_mul,abs_of_nonneg (coupling_nn hs _)]
  refine (mul_le_mul_of_nonneg_left ((hb y).trans
    (mul_le_mul_of_nonneg_left (w_tri hp x y) hK)) (coupling_nn hs _)).trans_eq ?_
  unfold weightedJ
  ring

lemma field_growth (hs : s ∈ Ioo (3/4:ℝ) 1) (hp : p ∈ Icc (0:ℝ) (3/2))
    {σ : Spin} (h : Growth p σ) :
    ∃ N : ℕ, ∀ (E : Finset Site) (i : E), |field s 0 E σ i| ≤ N * w p i.val := by
  obtain ⟨K,hK,hb⟩ := h
  obtain ⟨N,hN⟩ := exists_nat_gt (K * ∑' z, weightedJ s p z)
  refine ⟨N,fun E i => ?_⟩
  let e := Equiv.subLeft i.val
  have ht := ((summableJ hs hp.2).comp_injective e.injective).mul_left (K * w p i.val)
  have hh := outside_le hs hp.1 (zero_le_one.trans hK) hb E i.val
  have hu := Summable.of_norm_bounded ht hh
  rw [field,zero_add,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hu.norm).trans ((hu.norm.tsum_le_tsum hh ht).trans ?_)
  rw [tsum_mul_left, show (∑' y, weightedJ s p (i.val-y)) = ∑' z, weightedJ s p z from
    e.tsum_eq (weightedJ s p)]
  exact (mul_right_comm _ _ _).trans_le (mul_le_mul_of_nonneg_right hN.le (w_pos _ _).le)

lemma growth_tempered {σ : Spin} (h : SpinField.Admissible σ) : Growth (3/2) σ := by
  obtain ⟨C,hC⟩ := h
  let K := 1 + 27 * |C|
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  refine ⟨K,hK,fun x => ?_⟩
  have h1 := Finset.single_le_sum (f := fun z => (σ z)^2)
    (fun _ _ => sq_nonneg _) (SpinField.mem_of_distance (z := x) (Nat.le_succ _))
  have h2 := (h1.trans (hC _ (Nat.succ_pos _))).trans
    (mul_le_mul (le_abs_self _) (SpinField.card_bound _) (by positivity) (abs_nonneg _))
  refine le_of_sq_le_sq ?_ (mul_nonneg (zero_le_one.trans hK) (w_pos _ _).le)
  rw [sq_abs,mul_pow,w_sq,show (2:ℝ)*(3/2) = (↑(3:ℕ) : ℝ) by norm_num, w,
    Real.rpow_natCast, add_comm (1:ℝ)]
  rw [← mul_assoc] at h2
  refine h2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  unfold K
  nlinarith [abs_nonneg C]

lemma summable_inv_fifth : Summable (fun z : Site => (1 + (distance z : ℝ))⁻¹ ^ 5) := by
  have h : SpinField.Admissible (fun _ => 1) := by
    exact ⟨1,fun _ _ => by simp⟩
  refine (SpinField.weight_summable h).congr fun z => ?_
  simp [SpinField.weight,add_comm]

end
end ConformalQFT.Lattice.Uniqueness
