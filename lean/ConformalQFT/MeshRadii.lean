import ConformalQFT.MeshDisplay
import ConformalPhi4.BMS.Contours

/-! A common contour radius for the fluctuation and extraction estimates,
and a coupling threshold uniform in the exponent and in `c ≥ cmin`. -/

namespace ConformalQFT.Lattice.Mesh.Contour
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical BMS.Order.Interpolation
  BMS.Order.Stability

attribute [local irreducible] Dg BMS.Order.Readout.count rcount

theorem choose_radii (n L : ℕ) {J T C D κ : ℝ} (hl : 1 ≤ L) (hJ : 0 < J) (hT : 0 < T)
    (hC : 0 < C) (hD : 0 < D) (hk : 0 < κ) :
    ∃ R > (0:ℝ), ∃ r > (0:ℝ), 3 + 54 * BMS.Order.Extract.fee n L 0 ≤ R ∧
      D * powers r ≤ ((Dg L:ℝ) * BMS.Order.Fluct.fee L 4)⁻¹ ∧
      (((n:ℝ)+1) * BMS.Order.Fluct.fee L 4) * (D * powers r) ≤ 1/54 ∧
      vacuumCost L J T * powers r ≤ Real.log 2 ∧ R * powers r ≤ margin n L J T C κ := by
  let R := 3 + 54 * BMS.Order.Extract.fee n L 0
  let a := ((n:ℝ)+1) * BMS.Order.Fluct.fee L 4
  let b := ((Dg L:ℝ) * BMS.Order.Fluct.fee L 4)⁻¹
  have hR : 0 < R := by
    have := BMS.Order.Extract.fee_pos n L 0
    unfold R
    positivity
  have hg := zero_lt_one.trans_le (one_le_Dg (L := L))
  have hf : 0 < BMS.Order.Fluct.fee L 4 := by
    have hL : 0 < (L:ℝ) := by exact_mod_cast hl
    have hb := zero_lt_one.trans_le (BMS.Order.Fluct.buffer_one 4)
    unfold BMS.Order.Fluct.fee
    exact mul_pos hg (mul_pos (pow_pos hb _) (pow_pos hL _))
  have ha : 0 < a := mul_pos (by positivity) hf
  have hb : 0 < b := inv_pos.mpr (mul_pos hg hf)
  have hv := vacuumCost_pos L hJ hT
  have hm := margin_pos hJ hT hC.le hk n L
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨r, hr, h⟩ := choose_powers (a :=
    min (min (b / D) ((1/54) / (a*D)))
      (min (Real.log 2 / vacuumCost L J T) (margin n L J T C κ / R))) (by positivity)
  simp only [le_min_iff] at h
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := h
  refine ⟨R, hR, r, hr, le_rfl, (le_div_iff₀' hD).mp h₁, ?_,
    (le_div_iff₀' hv).mp h₃, (le_div_iff₀' hR).mp h₄⟩
  rw [← mul_assoc]
  exact (le_div_iff₀' (mul_pos ha hD)).mp h₂

theorem choose_threshold {n L : ℕ} (hn : 9 ≤ n) (hl : 1 ≤ L) {cmin A J : ℝ} (hc : 0 < cmin) :
    ∃ d₀ > (0:ℝ), ∀ d ∈ Ioc 0 d₀, ∀ ε ∈ Ioc (0:ℝ) (1/5), ∀ c : ℝ, cmin ≤ c →
      d ≤ 1 ∧ d*(L:ℝ)^4 ≤ cap n J ^ 4 ∧ (L:ℝ)^2*(A*d^(2-1/6:ℝ)) ≤ d ∧
      (referenceRadius L ε / activityRadius c d)^n ≤ d^2 ∧ 1 ≤ activityRadius c d := by
  obtain ⟨s, hs, hread⟩ := BMS.Order.readout_threshold n L cmin A
  have hL : 1 ≤ (L:ℝ) := by exact_mod_cast hl
  have hp := zero_lt_one.trans_le hL
  have hcap := (cap_bounds n J).1
  refine ⟨min s (cap n J ^ 4 / (L:ℝ)^4), by positivity, ?_⟩
  intro d hd ε he c hc'
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hd.2
  obtain ⟨hd₁, _, hq, hm⟩ := hread d ⟨hd.1, h₁⟩
  have he' : ε ∈ Ioc (0:ℝ) 1 := ⟨he.1, he.2.trans (by norm_num)⟩
  have hr := BMS.Order.Readout.ratio hn hl he' hc hc' ⟨hd.1, hd₁⟩ hq
  refine ⟨hd₁, (le_div_iff₀ (pow_pos hp 4)).mp h₂, hm, hr, ?_⟩
  have ht : 1 ≤ referenceRadius L ε := Real.one_le_rpow hL (by linarith [he.1])
  have ha : 0 < activityRadius c d := mul_pos (hc.trans_le hc') (Real.rpow_pos_of_pos hd.1 _)
  refine ht.trans ((div_le_one ha).mp ?_)
  exact (pow_le_one_iff_of_nonneg (div_nonneg (zero_le_one.trans ht) ha.le) (by omega : n ≠ 0)).mp
    (hr.trans (pow_le_one₀ hd.1.le hd₁))

end ConformalQFT.Lattice.Mesh.Contour
