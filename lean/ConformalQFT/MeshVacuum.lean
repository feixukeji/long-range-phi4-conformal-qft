import ConformalQFT.MeshQJets
import ConformalPhi4.BMS.ContoursDisk

/-! The scalar part of mesh extraction. The quadratic term averages
fourth-power rows over one block. The cubic term counts the fine blocks
carrying the constant coefficient after Wick conversion. -/

namespace ConformalQFT.Lattice.Mesh.Contour
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical BMS.Order.Interpolation
  BMS.Order.Stability

attribute [local irreducible] BMS.Order.Readout.count rcount
set_option maxHeartbeats 1200000

private lemma qVacuum_bound {M L : ℕ} {J d : ℝ} {v : ℕ → Site → ℝ} {g : ℂ}
    {W : Finset Blk} {l : Blk} (hM : Odd M) (hg : ‖g‖ ≤ 3*d)
    (hv : ∀ x, |rowIntegral M l.lev (v 4) W x| ≤ BMS.Order.Readout.sectionCost L J 4) :
    ‖qVacuum M v g W l‖ ≤ vq L J * d^2 := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM.pos
  have hrow (x : Site) :
      ‖12 * g^2 * (rowIntegral M l.lev (v 4) W x : ℂ)‖ ≤ vq L J * d^2 := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      show ‖(12:ℂ)‖ = (12:ℝ) by norm_num]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hg 2)
      (by norm_num : (0:ℝ) ≤ 12)) (hv x) (abs_nonneg _) (by positivity)).trans_eq ?_
    unfold vq
    ring
  rw [qVacuum, norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ (pow_pos hm 3)]
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum fun x _ => hrow x).trans ?_)
  rw [Finset.sum_const, Mesh.volume hM, nsmul_eq_mul, Nat.cast_pow, mul_comm]

private lemma wick_bound {c J U : ℝ} {a : Fin 6 → ℂ} (hc : |c| ≤ J)
    (ha : ∀ i, ‖a i‖ ≤ U) :
    ‖wickConstant c a‖ ≤ (1+J+3*J^2) * U := by
  have hJ := (abs_nonneg _).trans hc
  have hU := (norm_nonneg _).trans (ha 5)
  unfold wickConstant
  refine ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans ?_
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    show ‖(3:ℂ)‖ = (3:ℝ) by norm_num]
  calc
    _ ≤ U + J*U + 3*J^2*U := by gcongr <;> apply ha
    _ = _ := by ring

private lemma rVacuum_bound {L : ℕ} {c d η J R : ℝ} {a : Coefficients}
    (hc : |c| ≤ J) (hR : 0 < R) (hd : 0 < d)
    (ha : ∀ X, IsPoly L 0 X → X.card ≤ 8 → ∀ i, ‖a X i‖ ≤ R*d^(11/4-η))
    {W : Finset Blk} (hw : W.card ≤ 8) (l : Blk) :
    ‖rVacuum L c W l a‖ ≤ vr L J R * d^(11/4-η) := by
  let B := (1+J+3*J^2) * (R*d^(11/4-η))
  have hJ := (abs_nonneg _).trans hc
  have hb : 0 ≤ B := by unfold B; positivity
  have hblock (X : Finset Blk) (hx : X ∈ FSp.clos L W) :
      ‖∑ _x ∈ X.filter (fun x => up (L := L) x = l), wickConstant c (a X)‖ ≤ 8*B := by
    obtain ⟨hp, h8, _⟩ := (Finset.mem_filter.mp hx).2
    have hwick : ‖wickConstant c (a X)‖ ≤ B := wick_bound hc (ha X hp h8)
    refine (norm_sum_le ..).trans ((Finset.sum_le_sum fun _ _ => hwick).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_filter_le _ _).trans h8) hb
  have hcount : ((FSp.clos L W).card:ℝ) ≤ rcount L := by
    unfold rcount
    exact Nat.cast_le.mpr (card_clos_le (L := L) hw)
  unfold rVacuum
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum hblock).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcount (by positivity : 0 ≤ 8*B)).trans_eq ?_
  unfold vr B
  ring

theorem vacuum_bound {F : ℝ → ℝ} {ε d η J R : ℝ} {L : ℕ} (he : ε ∈ Ioc (0:ℝ) (1/5))
    (ho : Odd L) (k : ℕ) (hJ : 0 < J) (hR : 0 < R) (hd : 0 < d)
    (hc : ∀ z, |Shell.covariance F (power ε) (scalingDimension ε) L k z| ≤ J)
    (hc' : ∀ z, |Shell.covariance F (power ε) (scalingDimension ε) L (k+1) z| ≤ J)
    {g : ℂ} (hg : ‖g‖ ≤ 3*d) {a : Coefficients}
    (ha : ∀ X, IsPoly L 0 X → X.card ≤ 8 → ∀ i, ‖a X i‖ ≤ R*d^(11/4-η))
    (z : ℂ) (l : Blk) :
    let c := Shell.covariance F (power ε) (scalingDimension ε) L (k+1) 0
    ‖Mesh.Step.vacuum (L^k) L (scalingDimension ε) c (added F (power ε) L k) g a z l‖ ≤
      vacuumCost L J R * amount d η z := by
  intro c
  have hL : 1 ≤ (L:ℝ) := by exact_mod_cast ho.pos
  have hct : |(L:ℝ)^(-(2*scalingDimension ε))*c| ≤ J := by
    have hs : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith [he.2]
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg L) _)]
    exact (mul_le_of_le_one_left (abs_nonneg c)
      (Real.rpow_le_one_of_one_le_of_nonpos hL (neg_nonpos.mpr (by positivity)))).trans (hc' 0)
  have hdim : (3-2*power ε)/2 = scalingDimension ε := by unfold power scalingDimension; ring
  have hq₀ := vq_nn L hJ
  have hr₀ := vr_nn L hJ hR
  have ht := amount_nn hd η z
  unfold Mesh.Step.vacuum
  refine (BMS.Order.Readout.sm_sum ho.pos l (mul_nonneg (add_nonneg hq₀ hr₀) ht) ?_).trans ?_
  · intro W hw
    obtain ⟨hp, h8, _⟩ := (mem_sm_iff ho.pos).mp hw
    have hi := Mesh.section_bound (F := F) (l := l) (power_interval he) ho k hJ
      (by rw [hdim]; exact hc) (by rw [hdim]; exact hc') h8 hp.2 4
    have hq := qVacuum_bound (v := added F (power ε) L k) (l := l) (ho.pow.mul ho) hg hi
    have hr := rVacuum_bound hct hR hd ha h8 l
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul (z^2), norm_mul (z^3), norm_pow, norm_pow]
    refine (add_le_add (mul_le_mul_of_nonneg_left hq (by positivity))
      (mul_le_mul_of_nonneg_left hr (by positivity))).trans ?_
    rw [mul_left_comm _ (vq L J), mul_left_comm _ (vr L J R), amount, mul_add (vq L J + vr L J R)]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hr₀) (by positivity))
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hq₀) (by positivity))
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) ht

end ConformalQFT.Lattice.Mesh.Contour
