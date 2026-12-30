import ConformalQFT.LatticeDefinitions

/-! Dyadic bound for a truncated singular kernel on the three-dimensional
mesh. Splitting at the truncated distance includes the diagonal. -/

namespace ConformalQFT.Lattice.Mesh

open Set ConformalPhi4

private lemma mesh_volume {d r : ℝ} (hd : 0 < d) (hr : 0 < r) (E : Finset Site)
    (hE : ∀ z ∈ E, max ‖d • embed z‖ d ≤ r) :
    d^3 * E.card ≤ 27 * r^3 := by
  rcases E.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · rw [Finset.card_empty, Nat.cast_zero, mul_zero]
    positivity
  have hdr : d ≤ r := (le_max_right _ _).trans (hE z hz)
  let N := ⌊r/d⌋₊
  have hsub : E ⊆ cube N := by
    intro y hy
    have he := (max_le_iff.mp (hE y hy)).1
    rw [norm_smul_of_nonneg hd.le, mul_comm, ← le_div_iff₀ hd] at he
    refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
    have hi : |(y i : ℝ)| ≤ ‖embed y‖ := PiLp.norm_apply_le (embed y) i
    have hn : (y i).natAbs ≤ N := by
      refine Nat.le_floor ?_
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      exact hi.trans he
    omega
  have hc : (cube N).card = (2*N+1)^3 := by
    rw [cube, Fintype.card_piFinset_const, Int.card_Icc]
    congr 1
    omega
  have hn : (N : ℝ) * d ≤ r := (le_div_iff₀ hd).mp (Nat.floor_le (by positivity))
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card hsub))
    (pow_nonneg hd.le 3)) ?_
  rw [hc]
  push_cast
  rw [← mul_pow, show (27:ℝ) = 3^3 by norm_num, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

private lemma annulus {b d r : ℝ} (hb : 0 < b) (hd : 0 < d) (hr : 0 < r)
    (E : Finset Site) (hE : ∀ z ∈ E, max ‖d • embed z‖ d ≤ r)
    (hlo : ∀ z ∈ E, r/2 ≤ max ‖d • embed z‖ d) :
    d^3 * (∑ z ∈ E, (max ‖d • embed z‖ d)^(-b)) ≤ 27 * (2:ℝ)^b * r^(3-b) := by
  calc
    _ ≤ d^3 * ∑ _z ∈ E, (r/2)^(-b) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z hz => ?_) (by positivity)
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (hlo z hz) (neg_nonpos.mpr hb.le)
    _ = (d^3 * E.card) * (r/2)^(-b) := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ (27 * r^3) * (r/2)^(-b) :=
      mul_le_mul_of_nonneg_right (mesh_volume hd hr E hE) (by positivity)
    _ = _ := by
      rw [Real.div_rpow hr.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
        div_inv_eq_mul, sub_eq_add_neg, Real.rpow_add hr, Real.rpow_ofNat]
      ring

theorem dyadic_bound {b : ℝ} (hb : b ∈ Ioo (0:ℝ) 3) :
    ∃ C > (0:ℝ), ∀ d > (0:ℝ), ∀ r ≥ d, ∀ E : Finset Site,
      (∀ z ∈ E, ‖d • embed z‖ ≤ r) →
      d^3 * (∑ z ∈ E, (max ‖d • embed z‖ d)^(-b)) ≤ C * r^(3-b) := by
  let q := (1/2:ℝ)^(3-b)
  have hq : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hb.2)
  let C := 27 * (2:ℝ)^b / (1-q)
  have hc : 0 < C := div_pos (by positivity) (sub_pos.mpr hq)
  have he : C * q + 27 * (2:ℝ)^b = C := by
    have h : C * (1-q) = 27 * (2:ℝ)^b := div_mul_cancel₀ _ (sub_pos.mpr hq).ne'
    linarith only [h]
  refine ⟨C, hc, fun d hd => ?_⟩
  have aux (n : ℕ) (r : ℝ) (hr : 0 < r) (hn : r < d * 2^n) (E : Finset Site)
      (hE : ∀ z ∈ E, max ‖d • embed z‖ d ≤ r) :
      d^3 * (∑ z ∈ E, (max ‖d • embed z‖ d)^(-b)) ≤ C * r^(3-b) := by
    induction n generalizing r E with
    | zero =>
      rw [pow_zero, mul_one] at hn
      have hempty : E = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz =>
        hn.not_ge ((le_max_right _ _).trans (hE z hz))
      rw [hempty, Finset.sum_empty, mul_zero]
      positivity
    | succ n ih =>
      let P (z : Site) := max ‖d • embed z‖ d ≤ r/2
      have hi := ih (r/2) (by positivity) (by rw [pow_succ] at hn; linarith)
        (E.filter P) (fun _ hz => (Finset.mem_filter.mp hz).2)
      have ho := annulus hb.1 hd hr (E.filter (fun z => ¬P z))
        (fun z hz => hE z (Finset.mem_filter.mp hz).1)
        (fun z hz => le_of_not_ge (Finset.mem_filter.mp hz).2)
      rw [← Finset.sum_filter_add_sum_filter_not E P, mul_add]
      refine (add_le_add hi ho).trans_eq ?_
      rw [show r/2 = (1/2:ℝ) * r by ring, Real.mul_rpow (by norm_num) hr.le,
        ← mul_assoc, ← add_mul, he]
  intro r hdr E hE
  obtain ⟨n, _, hn⟩ := exists_nat_pow_near ((one_le_div hd).mpr hdr) (by norm_num : (1:ℝ) < 2)
  exact aux (n+1) r (hd.trans_le hdr) (by rw [mul_comm]; exact (div_lt_iff₀ hd).mp hn)
    E (fun z hz => max_le (hE z hz) hdr)

end ConformalQFT.Lattice.Mesh
