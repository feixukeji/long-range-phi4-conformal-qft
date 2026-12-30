import ConformalQFT.MeshAbsorb
import ConformalQFT.MeshQJets
import ConformalQFT.MeshRJets
import ConformalQFT.MeshExtractBound

/-! Stability of the mesh extraction disk. The quadratic and remainder
terms share the same parent-block budget, with independent complex
weights for the small polymers containing that block. -/

namespace ConformalQFT.Lattice.Mesh.Contour
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical BMS.Order.Stability
open scoped ENNReal ContDiff

attribute [local irreducible] BMS.Order.Readout.count rcount

private lemma extraction_cost {n L : ℕ} {A B d η U : ℝ} (z : ℂ)
    (hB : 0 < B) (hA : 0 < A) (hd : 0 < d) (hU : 0 ≤ U) :
    ‖z‖^2 * (9 * qcost n L B * d^2 * U) + ‖z‖^3 * (rcost n L * (A*d^(11/4-η)) * U) ≤
      price n L B A * amount d η z * U := by
  have hq : 9 * qcost n L B ≤ price n L B A :=
    (le_add_of_nonneg_left zero_le_one).trans
      (le_add_of_nonneg_right (mul_nonneg (rcost_nn n L) hA.le))
  have hr : rcost n L * A ≤ price n L B A :=
    le_add_of_nonneg_left (add_nonneg zero_le_one (mul_nonneg (by norm_num) (qcost_nn hB n L)))
  calc
    _ = (9 * qcost n L B * (‖z‖^2 * d^2) + rcost n L * A * (‖z‖^3 * d^(11/4-η))) * U := by ring
    _ ≤ _ := by
      rw [amount, mul_add (BMS.Order.Stability.price ..)]
      exact mul_le_mul_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_right hq (by positivity))
        (mul_le_mul_of_nonneg_right hr (by positivity))) hU

theorem stable_disk {σ n L : ℕ} {hσ : 2 ≤ σ} {F : ℝ → ℝ} {ε d η A B C κ R h : ℝ}
    {g m z : ℂ} {a : Coefficients} {star : Bool}
    (hs : 4 ≤ σ) (hC : 0 ≤ C) (hS : Sob σ hσ C) (ho : Odd L) (he : ε ∈ Ioc (0:ℝ) (1/5))
    (k : ℕ) (hB : 0 < B)
    (hc : ∀ y, |Shell.covariance F (power ε) (scalingDimension ε) L k y| ≤ B)
    (hc' : ∀ y, |Shell.covariance F (power ε) (scalingDimension ε) L (k+1) y| ≤ B)
    (hA : 0 < A) (hk : 0 < κ) (hd : d ∈ Ioc (0:ℝ) 1) (hd' : d ≤ cap n B ^ 4)
    (hh : 0 < h) (hh' : d*h^4 ≤ cap n B ^ 4)
    (hr : d/2 ≤ g.re) (hg : ‖g‖ ≤ 3*d) (hm : ‖m‖ ≤ d)
    (ha : ∀ X, IsPoly L 0 X → X.card ≤ 8 → ∀ i, ‖a X i‖ ≤ A*d^(11/4-η)) (hR : 0 ≤ R)
    (hsmall : R * amount d η z ≤ margin n L B A C κ * d ∨
      (R * amount d η z ≤ margin n L B A C κ ∧ star = true ∧ h ≤ L)) :
    let c := Shell.covariance F (power ε) (scalingDimension ε) L (k+1) 0
    Counterterm.Stable (hσ := hσ) n (L^k*L) L star h κ R g m c
      (fun W l (φ : BMS.Field σ hσ {l}) =>
        z^2*meshExtractQ (L^k*L) (added F (power ε) L k) g c W φ +
        z^3*meshExtractR (L^k) L (scalingDimension ε) W a φ) := by
  intro c l _ w hw
  apply BMS.Order.Extract.charge_le.mpr
  intro φ hφ
  have T : TraceBound σ hσ {l} := trace_bound_uniform hs
  have hM : Odd (L^k) := ho.pow
  have hdim : (3-2*power ε)/2 = scalingDimension ε := by unfold power scalingDimension; ring
  have he' : ε ∈ Ioc (0:ℝ) 1 := ⟨he.1, by linarith only [he.2]⟩
  have hb := meshBudget_pos (h := h) (L^k*L) hC φ
  let P (W : Finset Blk) (ψ : BMS.Field σ hσ {l}) :=
    z^2 * meshExtractQ (L^k*L) (added F (power ε) L k) g c W ψ +
    z^3 * meshExtractR (L^k) L (scalingDimension ε) W a ψ
  have hP (W : Finset Blk) (hW : W ∈ sm L l) :
      QEstimate.Jets (directionNorm σ hσ {l}) φ h n
        (price n L B A * amount d η z * meshBudget (L^k*L) C h φ) (P W) := by
    obtain ⟨hp,h8,_⟩ := (mem_sm_iff ho.pos).mp hW
    have hv := Mesh.section_bound (F := F) (l := l) (power_interval he) ho k hB
      (by rw [hdim]; exact hc) (by rw [hdim]; exact hc') h8 hp.2
    have hq := Mesh.q_jets (n := n) (L := L) (W := W) (v := added F (power ε) L k)
      (hM.mul ho) T hC hB (fun j _ => hv j) (hc' 0) hh hg φ
    have hrem := Mesh.r_jets (n := n) hM T hC hS ho he'
      (mul_nonneg hA.le (Real.rpow_nonneg hd.1.le _)) ha h8 hh φ
    exact ((times hq (norm_pow z 2).le).add (times hrem (norm_pow z 3).le)).mono
      (extraction_cost z hB hA hd.1 hb.le)
  have hsum := sum_jets (sm L l) (F := fun W ψ => w W * P W ψ)
    (fun W hW => times (hP W hW) (hw W hW))
  refine Contour.exp_perturbation (hM.mul ho) hs hr hg hm (hc' 0) hd.1 hd' hh hh' φ hsum ?_
  have hd4 := hh'.trans (pow_le_one₀ (cap_bounds n B).1.le (cap_bounds n B).2)
  have hpoint : R * amount d η z ≤ margin n L B A C κ * d ∨
      (R * amount d η z ≤ margin n L B A C κ ∧ φ = 0 ∧ h ≤ L) :=
    hsmall.imp_right fun h0 => ⟨h0.1, hφ h0.2.1, h0.2.2⟩
  refine le_trans ?_ (Contour.absorb (hM.mul ho) hB hA hC hk hd hh hd4 φ hpoint)
  have hp := price_pos hB hA n L
  have hz := amount_nn hd.1 η z
  calc
    _ ≤ (1 + n * (2:ℝ)^n) * (BMS.Order.Readout.count *
        (2*R * (price n L B A * amount d η z * meshBudget (L^k*L) C h φ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (BMS.Order.Readout.sm_count ho.pos l)
        (by positivity)) (by positivity)
    _ = _ := by unfold factor; ring

end ConformalQFT.Lattice.Mesh.Contour
