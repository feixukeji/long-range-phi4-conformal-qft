import ConformalQFT.MeshDyadic

/-! Dyadic sums with a truncation radius independent of the mesh spacing.
The innermost ball includes the origin, also when the two radii coincide. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory ConformalPhi4 Set
open private mesh_volume from ConformalQFT.MeshDyadic

namespace PowerSum

private lemma inner_bound {d r q : ℝ} (hd : 0 < d) (hdr : d ≤ r) (hq : 0 ≤ q)
    (E : Finset Site) (hE : ∀ z ∈ E, ‖d • embed z‖ ≤ 2*r) :
    d^3 * (∑ z ∈ E, (max ‖d • embed z‖ r)^(-q)) ≤ 216 * r^(3-q) := by
  have hr := hd.trans_le hdr
  have hv := mesh_volume hd (by positivity : 0 < 2*r) E
    (fun z hz => max_le (hE z hz) (by linarith))
  calc
    _ ≤ d^3 * ∑ _z ∈ E, r^(-q) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ =>
        Real.rpow_le_rpow_of_nonpos hr (le_max_right ..) (neg_nonpos.mpr hq)) (by positivity)
    _ = (d^3 * E.card) * r^(-q) := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ 27 * (2*r)^3 * r^(-q) := mul_le_mul_of_nonneg_right hv (by positivity)
    _ = _ := by rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_ofNat]; ring

/-- Double the cutoff only on the outer part, where the summand is unchanged. -/
private lemma layers {d q : ℝ} (hd : 0 < d) (hq : 0 ≤ q) (n : ℕ) {r : ℝ} (hdr : d ≤ r)
    (E : Finset Site) (hE : ∀ z ∈ E, ‖d • embed z‖ ≤ 2^(n+1) * r) :
    d^3 * (∑ z ∈ E, (max ‖d • embed z‖ r)^(-q)) ≤
      216 * r^(3-q) * ∑ i ∈ Finset.range (n+1), ((2:ℝ)^(3-q))^i := by
  induction n generalizing r E with
  | zero =>
    simpa using inner_bound hd hdr hq E (by simpa using hE)
  | succ n ih =>
    have hr := hd.trans_le hdr
    let P (z : Site) := ‖d • embed z‖ ≤ 2*r
    let D := E.filter fun z => ¬ P z
    have hi := inner_bound hd hdr hq (E.filter P) fun _ hz => (Finset.mem_filter.mp hz).2
    have ho := ih (r := 2*r) (by linarith) D fun z hz => by
      refine (hE z (Finset.mem_filter.mp hz).1).trans_eq ?_
      rw [pow_succ _ (n+1), mul_assoc]
    have he : (∑ z ∈ D, (max ‖d • embed z‖ r)^(-q)) =
        ∑ z ∈ D, (max ‖d • embed z‖ (2*r))^(-q) := by
      refine Finset.sum_congr rfl fun z hz => ?_
      have hz' : 2*r < ‖d • embed z‖ := lt_of_not_ge (Finset.mem_filter.mp hz).2
      rw [max_eq_left (by linarith : r ≤ ‖d • embed z‖), max_eq_left hz'.le]
    rw [← he] at ho
    rw [← Finset.sum_filter_add_sum_filter_not E P, mul_add]
    refine (add_le_add hi ho).trans_eq ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le, geom_sum_succ (n := n+1)]
    ring

private lemma unit_ball {L d q : ℝ} (hL : 1 ≤ L) (hd : 0 < d) (hdL : d ≤ L⁻¹)
    (hq : 0 ≤ q) (E : Finset Site) (hE : ∀ z ∈ E, ‖d • embed z‖ ≤ 1) :
    ∃ n : ℕ, (2:ℝ)^n ≤ L ∧
      d^3 * (∑ z ∈ E, (max ‖d • embed z‖ L⁻¹)^(-q)) ≤
        216 * L^(q-3) * ∑ i ∈ Finset.range (n+1), ((2:ℝ)^(3-q))^i := by
  obtain ⟨n, hn, ht⟩ := exists_nat_pow_near hL (by norm_num : (1:ℝ) < 2)
  have hl := zero_lt_one.trans_le hL
  refine ⟨n, hn, (layers hd hq n hdL E fun z hz => (hE z hz).trans ?_).trans_eq ?_⟩
  · rw [← div_eq_mul_inv, one_le_div hl]
    exact ht.le
  · rw [Real.inv_rpow hl.le, ← Real.rpow_neg hl.le, neg_sub]

lemma critical {L d : ℝ} (hL : 2 ≤ L) (hd : 0 < d) (hdL : d ≤ L⁻¹)
    (E : Finset Site) (hE : ∀ z ∈ E, ‖d • embed z‖ ≤ 1) :
    d^3 * (∑ z ∈ E, (max ‖d • embed z‖ L⁻¹)^(-(3:ℝ))) ≤
      (432 / Real.log 2) * Real.log L := by
  obtain ⟨n, hn, hb⟩ := unit_ball (one_le_two.trans hL) hd hdL (by norm_num : (0:ℝ) ≤ 3) E hE
  have hu := Real.log_le_log (by positivity) hn
  rw [Real.log_pow] at hu
  refine hb.trans ?_
  simp only [sub_self, Real.rpow_zero, one_pow, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_one]
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos one_lt_two)]
  linarith [Real.log_le_log two_pos hL]

/-- For every `q ≥ 4` the same geometric ratio bound `1/2` works. -/
lemma supercritical {L d q : ℝ} (hL : 1 ≤ L) (hd : 0 < d) (hdL : d ≤ L⁻¹)
    (hq : 4 ≤ q) (E : Finset Site) (hE : ∀ z ∈ E, ‖d • embed z‖ ≤ 1) :
    d^3 * (∑ z ∈ E, (max ‖d • embed z‖ L⁻¹)^(-q)) ≤ 432 * L^(q-3) := by
  obtain ⟨n, -, hb⟩ := unit_ball hL hd hdL (by linarith : 0 ≤ q) E hE
  have hr : (2:ℝ)^(3-q) ≤ 1/2 := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have hg (m : ℕ) : (∑ i ∈ Finset.range m, ((2:ℝ)^(3-q))^i) ≤ 2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [geom_sum_succ]
      have hh := mul_le_mul hr ih (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
      linarith
  have hl := zero_lt_one.trans_le hL
  exact hb.trans ((mul_le_mul_of_nonneg_left (hg _) (by positivity)).trans_eq (by ring))

end PowerSum
end ConformalQFT.Lattice.Mesh
