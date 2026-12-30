import ConformalQFT.MeshEnvelope

/-! The three terms of the quadratic extraction share one mesh average.
The section bound uses the mass of at most eight blocks, including the
diagonal whenever it belongs to the row. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical BMS.Order.Stability QEstimate
open scoped SchwartzMap Real FourierTransform
set_option maxHeartbeats 1200000

variable {σ M L n : ℕ} {hσ : 2 ≤ σ} {l : Blk} {C h B d : ℝ}

private noncomputable def qSite (v : ℕ → ℝ) (b : ℝ) (y : E3) (φ : BMS.Field σ hσ {l}) :=
  onsite (36 * (v 2 : ℂ)) (48 * (v 3 : ℂ)) b (blockValue φ y) + 12 * (v 4 : ℂ)

private lemma qSite_jets (T : TraceBound σ hσ {l}) (hC : 0 ≤ C) (hB : 0 < B)
    {v : ℕ → ℝ} (hv : ∀ j ∈ Icc (2:ℕ) 4, |v j| ≤ BMS.Order.Readout.sectionCost L B j)
    {b : ℝ} (hb : |b| ≤ B) (hh : 0 < h) {y : E3} (hy : y ∈ Flow.FC.cube l.pos)
    (φ : BMS.Field σ hσ {l}) :
    Jets (directionNorm σ hσ {l}) φ h n (qcost n L B * envelope C h φ y) (qSite v b y) := by
  let w := envelope C h φ y
  have hw : 1 < w := by
    unfold w envelope
    exact ((lt_add_of_pos_right _ (pow_pos hh 4)).trans_le
      (le_add_of_nonneg_right (mul_nonneg hC (CubeSobolev.gradient_nn φ)))).trans_le
        (le_add_of_nonneg_right (by positivity))
  have hb' : ‖(b:ℂ)‖ ≤ B := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hb
  have hc (a : ℝ) (ha : 0 ≤ a) (j : ℕ) (hj : j ∈ Icc (2:ℕ) 4) :
      ‖(a:ℂ) * (v j : ℂ)‖ ≤ a * BMS.Order.Readout.sectionCost L B j := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hv j hj) ha
  have h₆ : ‖6 * (b:ℂ)‖ ≤ 6 * B := by
    rw [norm_mul, show ‖(6:ℂ)‖ = (6:ℝ) by norm_num]
    exact mul_le_mul_of_nonneg_left hb' (by norm_num)
  have h₃ : ‖3 * (b:ℂ)^2‖ ≤ 3 * B^2 * w := by
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hw.le)
    rw [norm_mul, norm_pow, show ‖(3:ℂ)‖ = (3:ℝ) by norm_num]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb' 2) (by norm_num)
  have h₃₆ : ‖36 * (v 2 : ℂ)‖ ≤ 36 * BMS.Order.Readout.sectionCost L B 2 := by
    simpa using hc 36 (by norm_num) 2 (by norm_num)
  have h₄₈ : ‖48 * (v 3 : ℂ)‖ ≤ 48 * BMS.Order.Readout.sectionCost L B 3 := by
    simpa using hc 48 (by norm_num) 3 (by norm_num)
  have h₁₂ : ‖12 * (v 4 : ℂ)‖ ≤ 12 * BMS.Order.Readout.sectionCost L B 4 * w := by
    simpa using (hc 12 (by norm_num) 4 (by norm_num)).trans
      (le_mul_of_one_le_right (mul_nonneg (by norm_num)
        (BMS.Order.Readout.sectionCost_nonneg hB L 4)) hw.le)
  have hp := val_powers (n := n) (h := h) T hC hy φ (t := 1) (by simp)
  simp only [one_mul] at hp
  have h₄ := times ((hp.1.sub (times hp.2 h₆)).add (Jets.const _ h₃)) h₃₆
  have h₂ := times (hp.2.sub (Jets.const (b:ℂ) (hb'.trans (le_mul_of_one_le_right hB.le hw.le)))) h₄₈
  unfold qSite
  simp only [onsite, wick4, wick2, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]
  refine ((h₄.add h₂).add (Jets.const _ h₁₂)).mono ?_
  unfold qcost w
  exact le_of_eq (by ring)

theorem q_jets (hM : Odd M) (T : TraceBound σ hσ {l}) (hC : 0 ≤ C) (hB : 0 < B)
    {v : ℕ → Site → ℝ} {W : Finset Blk}
    (hv : ∀ j ∈ Icc (2:ℕ) 4, ∀ x, |rowIntegral M l.lev (v j) W x| ≤ BMS.Order.Readout.sectionCost L B j)
    {b : ℝ} (hb : |b| ≤ B) (hh : 0 < h) {g : ℂ} (hg : ‖g‖ ≤ 3*d) (φ : BMS.Field σ hσ {l}) :
    Jets (directionNorm σ hσ {l}) φ h n (9 * qcost n L B * d^2 * meshBudget M C h φ)
      (meshExtractQ M v g b W) := by
  let R := fun x j => rowIntegral M l.lev (v j) W x
  let f := fun x => qSite (hσ := hσ) (l := l) (R x) b (point M x).ofLp
  have he : meshExtractQ (hσ := hσ) (l := l) M v g b W =
      fun ψ => g^2 * ((∑ x ∈ sites M l.pos, f x ψ) / (M:ℂ)^3) := by
    funext ψ
    rw [meshExtractQ, qVacuum, ← add_div, ← Finset.sum_add_distrib, ← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold f qSite R onsite
    ring
  have hj := jets_average (h := h) (n := n) (A := qcost n L B) M (sites M l.pos) φ
    (fun x => envelope C h φ (point M x).ofLp) f (fun x hx =>
      qSite_jets T hC hB (fun j hj => hv j hj x) hb hh (cb_sub_cube (point_in_cb hM l hx)) φ)
  rw [envelope_sum hM] at hj
  have hg' : ‖g^2‖ ≤ (3*d)^2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hg 2
  rw [he]
  exact (times hj hg').mono (le_of_eq (by ring))

theorem section_bound {F : ℝ → ℝ} {s : ℝ} (hs : s ∈ Ioc (3/4:ℝ) (4/5)) (ho : Odd L)
    (k : ℕ) (hB : 0 < B)
    (hc : ∀ z, |Shell.covariance F s ((3-2*s)/2) L k z| ≤ B)
    (hd : ∀ z, |Shell.covariance F s ((3-2*s)/2) L (k+1) z| ≤ B)
    {W : Finset Blk} (hw : W.card ≤ 8) (hi : ∀ x ∈ W, x.lev = l.lev) (j : ℕ) (x : Site) :
    |rowIntegral (L^k*L) l.lev (added F s L k j) W x| ≤ BMS.Order.Readout.sectionCost L B j := by
  let H := L^k*L
  let U := ((L:ℝ)^2 * B + B)^j + B^j
  have hU : 0 ≤ U := by unfold U; positivity
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast ho.pos
  have hscale : (L:ℝ)^(2*((3-2*s)/2)) ≤ (L:ℝ)^2 :=
    (Real.rpow_le_rpow_of_exponent_le hl (by linarith [hs.1] : 2*((3-2*s)/2) ≤ 2)).trans_eq
      (Real.rpow_two _)
  have hu (z : Site) : |added F s L k j z| ≤ U := by
    unfold added U
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg L) _)]
      exact (mul_le_mul hscale (hc z) (abs_nonneg _) (sq_nonneg _)).trans
        (le_add_of_nonneg_right hB.le)
    · rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hd z) _
  have hH : Odd H := ho.pow.mul ho
  have hpos : 0 < (H:ℝ) := by exact_mod_cast hH.pos
  have hcard : ((rowSites H l.lev W x).card:ℝ) ≤ 8 * (H:ℝ)^3 := by
    have hsub : (rowSites H l.lev W x).card ≤ (region H W).card := Finset.card_filter_le ..
    rw [region_card hH hi] at hsub
    exact_mod_cast hsub.trans (Nat.mul_le_mul_right (H^3) hw)
  have hvol : MeasureTheory.volume.real (Metric.closedBall (0:E3) 1) = 8 := by
    rw [Measure.real, Real.volume_pi_closedBall _ zero_le_one, ENNReal.toReal_ofReal (by positivity)]
    norm_num
  rw [BMS.Order.Readout.sectionCost, hvol, rowIntegral, abs_div, abs_of_pos (pow_pos hpos 3),
    div_le_iff₀ (pow_pos hpos 3)]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun y _ => hu (x-y)).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hcard hU).trans_eq (by unfold U H; ring)

end ConformalQFT.Lattice.Mesh
