import ConformalQFT.Process

/-! Chaining a continuous field on a translated unit ball. -/

namespace ConformalQFT.Sample
open ConformalPhi4 MeasureTheory Filter Topology
noncomputable section

def maximum (x : R3) (ω : Sample) := 1 + ⨆ y : Metric.closedBall x 1, |ω y.val|

private def ballIncl (x : R3) : C(Metric.closedBall x 1, R3) :=
  ⟨Subtype.val, continuous_subtype_val⟩

private lemma maximum_norm (x : R3) (ω : Sample) :
    maximum x ω = 1 + ‖ω.comp (ballIncl x)‖ := by
  simp only [maximum, ContinuousMap.norm_eq_iSup_norm, Real.norm_eq_abs]
  rfl

lemma continuous_maximum (x : R3) : Continuous (maximum x) := by
  rw [funext (maximum_norm x)]
  exact continuous_const.add (ContinuousMap.continuous_precomp (ballIncl x)).norm

lemma one_le_maximum (x : R3) (ω : Sample) : 1 ≤ maximum x ω := by
  rw [maximum_norm]
  exact le_add_of_nonneg_right (norm_nonneg _)

lemma abs_le_maximum {x y : R3} (hy : y ∈ Metric.closedBall x 1) (ω : Sample) :
    |ω y| ≤ maximum x ω := by
  rw [maximum_norm, ← Real.norm_eq_abs]
  exact ((ω.comp (ballIncl x)).norm_coe_le_norm (⟨y, hy⟩ : Metric.closedBall x 1)).trans
    (le_add_of_nonneg_left zero_le_one)

namespace Chaining

/-- Pairs close enough to be successive approximations to the same point. -/
def edges (s : ℕ → Finset R3) (n : ℕ) : Finset (R3 × R3) :=
  (s n ×ˢ s (n+1)).filter fun e => dist e.1 e.2 ≤ 2 * (1/2 : ℝ) ^ n

def cost (x : R3) (r : ℝ) (m n : ℕ) (e : R3 × R3) (ω : Sample) :=
  (dist (ω (x + e.1)) (ω (x + e.2)) / r ^ n) ^ (2*m)

def level (s : ℕ → Finset R3) (x : R3) (r : ℝ) (m n : ℕ) (ω : Sample) : ℝ :=
  ∑ e ∈ edges s n, cost x r m n e ω

def factor (r : ℝ) := 3 + 1 / (1 - r)

lemma factor_pos {r : ℝ} (hr : r < 1) : 0 < factor r := by
  have : 0 < 1 - r := by linarith
  unfold factor
  positivity

lemma cost_nonneg {r : ℝ} (hr : 0 < r) (x : R3) (m n : ℕ) (e : R3 × R3) (ω : Sample) :
    0 ≤ cost x r m n e ω := by
  unfold cost
  positivity

lemma level_nonneg {r : ℝ} (hr : 0 < r) (s : ℕ → Finset R3) (x : R3) (m n : ℕ) (ω : Sample) :
    0 ≤ level s x r m n ω :=
  Finset.sum_nonneg fun e _ => cost_nonneg hr x m n e ω

variable {s : ℕ → Finset R3} {p : ℕ → R3 → R3}

private lemma ball_bound
    (hs : (s 0).card ≤ 1)
    (hp : ∀ n x, ‖x‖ ≤ (2 : ℝ) ^ n → p n x ∈ s n ∧ dist x (p n x) ≤ (1/2 : ℝ)^n)
    (x : R3) (ω : Sample) {r R : ℝ} (hr : r < 1)
    (h0 : ‖ω (x + p 0 0)‖ ≤ R)
    (hstep : ∀ n, ∀ e ∈ edges s n, dist (ω (x + e.1)) (ω (x + e.2)) ≤ R * r ^ n) :
    maximum x ω ≤ 1 + (R + R / (1-r)) := by
  have : Nonempty (Metric.closedBall x 1) := ⟨⟨x, Metric.mem_closedBall_self zero_le_one⟩⟩
  refine add_le_add_right (ciSup_le fun y : Metric.closedBall x 1 => ?_) _
  let z := y.val - x
  have hz : ‖z‖ ≤ 1 := by simpa [dist_eq_norm, z] using Metric.mem_closedBall.mp y.property
  have h n := hp n z (hz.trans (one_le_pow₀ (by norm_num)))
  have hbase : p 0 z = p 0 0 :=
    Finset.card_le_one.mp hs _ (h 0).1 _ (hp 0 0 (by simp)).1
  let u := fun n => ω (x + p n z)
  have ht : Tendsto (fun n => p n z) atTop (𝓝 z) := by
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)))
    exact fun n => (dist_comm _ _).trans_le (h n).2
  have hu : Tendsto u atTop (𝓝 (ω y.val)) := by
    have ht' : Tendsto (fun n => x + p n z) atTop (𝓝 (x + z)) := tendsto_const_nhds.add ht
    rw [show x + z = y.val by unfold z; abel] at ht'
    exact (ω.continuous.tendsto _).comp ht'
  have hd : dist (u 0) (ω y.val) ≤ R / (1-r) := by
    refine dist_le_of_le_geometric_of_tendsto₀ r R hr (fun n => hstep n (p n z, p (n+1) z) ?_) hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(h n).1, (h (n+1)).1⟩, ?_⟩
    have h₁ := (h (n+1)).2
    rw [pow_succ] at h₁
    dsimp only
    linarith [(h n).2, dist_triangle_left (p n z) (p (n+1) z) z,
      dist_nonneg (x := z) (y := p n z)]
  have h₁ : dist (u 0) 0 ≤ R := by simpa [u, hbase] using h0
  rw [← Real.norm_eq_abs, ← dist_zero_right]
  linarith [dist_triangle_left (ω y.val) 0 (u 0)]

/-- If every normalized increment and the initial value were smaller than
`maximum / factor`, the geometric chain would give a strict upper bound below
the maximum itself. Only one witnessing level is needed. -/
lemma witness
    (hs : (s 0).card ≤ 1)
    (hp : ∀ n x, ‖x‖ ≤ (2 : ℝ) ^ n → p n x ∈ s n ∧ dist x (p n x) ≤ (1/2 : ℝ)^n)
    {a m : ℕ} (ha : a ≤ 2*m) {r : ℝ} (hr : 0 < r) (hr' : r < 1) (x : R3) (ω : Sample) :
    (maximum x ω / factor r)^a ≤ 1 + ‖ω (x + p 0 0)‖^(2*m) ∨
    ∃ n, (maximum x ω / factor r)^a ≤ level s x r m n ω := by
  let R := maximum x ω / factor r
  have hR : 0 < R := div_pos (zero_lt_one.trans_le (one_le_maximum _ _)) (factor_pos hr')
  by_cases h : R ≤ 1
  · exact Or.inl ((pow_le_one₀ hR.le h).trans (le_add_of_nonneg_right (by positivity)))
  have hpow : R ^ a ≤ R ^ (2*m) := pow_le_pow_right₀ (le_of_not_ge h) ha
  by_cases h₀ : R ≤ ‖ω (x + p 0 0)‖
  · exact Or.inl ((hpow.trans (pow_le_pow_left₀ hR.le h₀ _)).trans (le_add_of_nonneg_left zero_le_one))
  right
  by_contra hbad
  have hstep (n : ℕ) (e : R3 × R3) (he : e ∈ edges s n) :
      dist (ω (x + e.1)) (ω (x + e.2)) ≤ R * r ^ n := by
    by_contra! hgt
    have hc : R ^ (2*m) ≤ cost x r m n e ω :=
      pow_le_pow_left₀ hR.le ((lt_div_iff₀ (pow_pos hr n)).mpr hgt).le _
    exact hbad ⟨n, (hpow.trans hc).trans
      (Finset.single_le_sum (fun e _ => cost_nonneg hr x m n e ω) he)⟩
  have hm := ball_bound hs hp x ω hr' (le_of_not_ge h₀) hstep
  have he : maximum x ω = R * (3 + 1 / (1-r)) := (div_mul_cancel₀ _ (factor_pos hr').ne').symm
  rw [mul_add, ← mul_div_assoc, mul_one] at he
  linarith

end Chaining
end
end ConformalQFT.Sample
