import ConformalQFT.Definitions

/-! A finite-net criterion for a continuous modification on three-dimensional space. -/

open ConformalPhi4 MeasureTheory Set Filter Topology

namespace ConformalQFT.Process

/-- Use a fixed cover of the unit ball at each refinement. This gives geometric
growth of the cardinalities even while the balls exhaust the whole space. -/
lemma exists_nets :
    ∃ (N : ℕ) (s : ℕ → Finset R3) (p : ℕ → R3 → R3), 1 ≤ N ∧
      (∀ n, (s n).card ≤ N ^ n) ∧
      ∀ n x, ‖x‖ ≤ (2 : ℝ) ^ n → p n x ∈ s n ∧ dist x (p n x) ≤ (1/2 : ℝ) ^ n := by
  classical
  obtain ⟨U, -, hU, hcov⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_closedBall (0 : R3) 1).totallyBounded (1/4) (by norm_num)
  let N := hU.toFinset.card + 1
  have aux (R : ℝ) (hR : 0 < R) (n : ℕ) :
      ∃ s : Finset R3, s.card ≤ N ^ n ∧
        ∀ x : R3, ‖x‖ ≤ R → ∃ y ∈ s, dist x y ≤ R * (1/4 : ℝ) ^ n := by
    induction n with
    | zero => exact ⟨{0}, by simp, fun x hx => ⟨0, by simp, by simpa using hx⟩⟩
    | succ n ih =>
      obtain ⟨s, hs, h⟩ := ih
      let r := R * (1/4 : ℝ) ^ n
      have hr : 0 < r := by unfold r; positivity
      refine ⟨(s ×ˢ hU.toFinset).image (fun yz => yz.1 + r • yz.2), ?_, fun x hx => ?_⟩
      · refine Finset.card_image_le.trans ?_
        rw [Finset.card_product, pow_succ]
        exact Nat.mul_le_mul hs (Nat.le_succ _)
      obtain ⟨y, hy, hxy⟩ := h x hx
      let w := r⁻¹ • (x - y)
      have hw : w ∈ Metric.closedBall (0 : R3) 1 := by
        unfold w
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr, mul_one]
        exact (dist_eq_norm x y) ▸ hxy
      obtain ⟨z, hz, hz'⟩ := mem_iUnion₂.mp (hcov hw)
      refine ⟨y + r • z, Finset.mem_image.mpr
        ⟨(y, z), Finset.mem_product.mpr ⟨hy, hU.mem_toFinset.mpr hz⟩, rfl⟩, ?_⟩
      have he : x - y = r • w := (smul_inv_smul₀ hr.ne' _).symm
      rw [dist_eq_norm, ← sub_sub, he, ← smul_sub, norm_smul,
        Real.norm_of_nonneg hr.le, ← dist_eq_norm, pow_succ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hz').le hr.le
  choose s hs h using fun n : ℕ => aux (2 ^ n) (by positivity) n
  have h' (n : ℕ) (x : R3) : ∃ y, ‖x‖ ≤ (2 : ℝ) ^ n →
      y ∈ s n ∧ dist x y ≤ (1/2 : ℝ) ^ n := by
    by_cases hx : ‖x‖ ≤ (2 : ℝ) ^ n
    · obtain ⟨y, hy, hxy⟩ := h n x hx
      rw [← mul_pow, show (2 : ℝ) * (1/4) = 1/2 by norm_num] at hxy
      exact ⟨y, fun _ => ⟨hy, hxy⟩⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose p hp using h'
  exact ⟨N, s, p, Nat.succ_pos _, hs, hp⟩

open scoped Classical in
noncomputable def grid (s : ℕ → Finset R3) (z : R3) (n : ℕ) : Finset R3 :=
  insert z (s n ∪ s (n + 1))

def Controlled (s : ℕ → Finset R3) (z : R3) (r : ℝ) (f : R3 → ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ x ∈ grid s z n, ∀ y ∈ grid s z n,
    dist x y ≤ 3 * (1/2 : ℝ) ^ n → dist (f x) (f y) ≤ r ^ n

private lemma continuous_limit {s : ℕ → Finset R3} {p : ℕ → R3 → R3}
    (hp : ∀ n x, ‖x‖ ≤ (2 : ℝ) ^ n → p n x ∈ s n ∧ dist x (p n x) ≤ (1/2 : ℝ) ^ n)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) {f : R3 → ℝ} (hf : Controlled s 0 r f) :
    ∃ g : C(R3, ℝ), ∀ x, Tendsto (fun n => f (p n x)) atTop (𝓝 (g x)) := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp hf
  let u := fun (x : R3) (n : ℕ) => f (p n x)
  have step (x : R3) (n : ℕ) (hn : N ≤ n) (hx : ‖x‖ ≤ 2 ^ n) :
      dist (u x n) (u x (n + 1)) ≤ r ^ n := by
    obtain ⟨ha, ha'⟩ := hp n x hx
    obtain ⟨hb, hb'⟩ := hp (n + 1) x (hx.trans (pow_le_pow_right₀ (by norm_num) (by omega)))
    refine hN n hn (p n x) (by simp [grid, ha]) (p (n + 1) x) (by simp [grid, hb]) ?_
    rw [pow_succ] at hb'
    linarith [dist_triangle_left (p n x) (p (n+1) x) x, dist_nonneg (x := x) (y := p n x)]
  have tail (x : R3) (n : ℕ) (hn : N ≤ n) (hx : ‖x‖ ≤ 2 ^ n) (k : ℕ) :
      dist (u x (k+n)) (u x (k+1+n)) ≤ r ^ n * r ^ k := by
    rw [show k + 1 + n = k + n + 1 by omega, ← pow_add, Nat.add_comm n k]
    exact step x _ (by omega) (hx.trans (pow_le_pow_right₀ (by norm_num) (by omega)))
  have hball := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)
  have lim (x : R3) : ∃ y, Tendsto (u x) atTop (𝓝 y) := by
    obtain ⟨n, hn, hx⟩ := ((eventually_ge_atTop N).and (hball.eventually_ge_atTop ‖x‖)).exists
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric r (r ^ n) (f := fun k => u x (k+n)) hr' (tail x n hn hx))
    exact ⟨y, (tendsto_add_atTop_iff_nat n).mp hy⟩
  choose g hg using lim
  have err (x : R3) (n : ℕ) (hn : N ≤ n) (hx : ‖x‖ ≤ 2 ^ n) :
      dist (u x n) (g x) ≤ r ^ n / (1 - r) := by
    simpa only [zero_add] using dist_le_of_le_geometric_of_tendsto₀ r (r ^ n)
      (f := fun k => u x (k+n)) hr' (tail x n hn hx) ((hg x).comp (tendsto_add_atTop_nat n))
  refine ⟨⟨g, continuous_iff_continuousAt.mpr fun x => ?_⟩, hg⟩
  refine Metric.continuousAt_iff.mpr fun ε hε => ?_
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr'
  have ht' : Tendsto (fun n : ℕ => r ^ n / (1-r) + r ^ n + r ^ n / (1-r)) atTop (𝓝 0) := by
    simpa using ((ht.div_const (1-r)).add ht).add (ht.div_const (1-r))
  obtain ⟨n, hn, hx, he⟩ := ((eventually_ge_atTop N).and
    ((hball.eventually_ge_atTop (‖x‖ + 1)).and (ht'.eventually (gt_mem_nhds hε)))).exists
  refine ⟨(1/2 : ℝ) ^ n, by positivity, fun y hy => ?_⟩
  have hx' : ‖x‖ ≤ 2 ^ n := by linarith
  have hy' : ‖y‖ ≤ 2 ^ n := by
    have ht := dist_triangle y x 0
    rw [dist_zero_right, dist_zero_right] at ht
    linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num : (1/2 : ℝ) ≤ 1) (n := n)]
  obtain ⟨hy₁, hy₂⟩ := hp n y hy'
  obtain ⟨hx₁, hx₂⟩ := hp n x hx'
  have hxy : dist (u y n) (u x n) ≤ r ^ n := by
    refine hN n hn _ (by simp [grid, hy₁]) _ (by simp [grid, hx₁]) ?_
    linarith [dist_triangle4 (p n y) y x (p n x), dist_comm y (p n y)]
  rw [dist_comm (g y)]
  exact (dist_triangle4 _ (u x n) (u y n) _).trans_lt (lt_of_le_of_lt
    (add_le_add (add_le_add (by rw [dist_comm]; exact err x n hn hx')
      (by rw [dist_comm]; exact hxy)) (err y n hn hy')) he)

/-- The extra grid point `z` allows comparison with any given coordinate
without taking an uncountable intersection of full-measure events. -/
lemma exists_continuous_version {μ : Measure (R3 → ℝ)}
    {s : ℕ → Finset R3} {p : ℕ → R3 → R3}
    (hp : ∀ n x, ‖x‖ ≤ (2 : ℝ) ^ n → p n x ∈ s n ∧ dist x (p n x) ≤ (1/2 : ℝ) ^ n)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (h : ∀ z, ∀ᵐ f ∂μ, Controlled s z r f) :
    ∃ F : (R3 → ℝ) → C(R3, ℝ), ∀ x, ∀ᵐ f ∂μ, F f x = f x := by
  classical
  have hF (f : R3 → ℝ) : ∃ g : C(R3, ℝ), Controlled s 0 r f →
      ∀ x, Tendsto (fun n => f (p n x)) atTop (𝓝 (g x)) := by
    by_cases hf : Controlled s 0 r f
    · obtain ⟨g, hg⟩ := continuous_limit hp hr hr' hf
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun hc => (hf hc).elim⟩
  choose F hF using hF
  refine ⟨F, fun x => ?_⟩
  filter_upwards [h 0, h x] with f h₀ hx
  refine tendsto_nhds_unique (hF f h₀ x) (tendsto_iff_dist_tendsto_zero.mpr ?_)
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr')
  filter_upwards [hx, (tendsto_pow_atTop_atTop_of_one_lt
    (show (1 : ℝ) < 2 by norm_num)).eventually_ge_atTop ‖x‖] with n h₁ h₂
  obtain ⟨ha, hb⟩ := hp n x h₂
  refine h₁ (p n x) (by simp [grid, ha]) x (by simp [grid]) ?_
  rw [dist_comm]
  linarith [dist_nonneg (x := x) (y := p n x)]

end ConformalQFT.Process
