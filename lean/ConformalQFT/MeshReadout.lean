import ConformalQFT.MeshStep
import ConformalPhi4.BMS.ReadoutBound

/-! Bounds for the six extraction coefficients of the averaged mesh remainder.
The radius ratio supplies the two powers of `d` separating the field and
zero-field estimates. -/

namespace ConformalQFT.Lattice.Mesh

open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open scoped SchwartzMap Real FourierTransform ENNReal

private lemma probe_size {u v : ℝ≥0∞} {T A d η q : ℝ}
    (hT : 0 < T) (hA : 0 < A) (hd : 0 < d) (hq : q ≤ d^2)
    (hf : u ≤ ENNReal.ofReal (T * (A*d^(3/4-η))))
    (hz : v ≤ ENNReal.ofReal (T * (A*d^(11/4-η)))) :
    v + ENNReal.ofReal q * u ≤ ENNReal.ofReal (T * (2*A) * d^(11/4-η)) := by
  refine (add_le_add hz (mul_le_mul (ENNReal.ofReal_le_ofReal hq) hf zero_le zero_le)).trans ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have heq : d^(11/4-η) = d^2 * d^(3/4-η) := by
    rw [← Real.rpow_two, ← Real.rpow_add hd]
    congr 1
    ring
  rw [heq]
  exact le_of_eq (by ring)

variable {K : 𝓢(ℝ,ℝ)} {F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)

include hr hB hF in
theorem probe_bound (n σ : ℕ) (ho' : 9 ≤ n) (hσ : 4 ≤ σ) (hu : σ ≤ 10) :
    ∃ κ₀ > (0:ℝ), ∀ κ ∈ Ioc 0 κ₀, ∀ κ' ∈ Ioc 0 κ, ∃ K₀ > (0:ℝ),
    ∀ {L : ℕ} (hl : 1 ≤ L) {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/5)) (k : ℕ) {d c A η J b : ℝ},
    0 < J → |b| ≤ J → 0 < A → 0 < c → 0 < d → d*(referenceRadius L ε)^4 ≤ 1 →
    (referenceRadius L ε / activityRadius c d)^n ≤ d^2 →
    ∀ u : Input σ ((by decide : 2 ≤ 4).trans hσ), ‖u.g‖ ≤ 3*d → ‖u.m‖ ≤ d →
    (∀ X, IsPoly L 0 X → ∃ R : BMS.Order.Activity n σ ((by decide : 2 ≤ 4).trans hσ) X, R.toFun = u.R X) →
    BMS.Order.globalFieldNorm n L 0 0 (activityRadius c d) κ u.R ≤ ENNReal.ofReal (A*d^(3/4-η)) →
    BMS.Order.globalZeroNorm n L 0 0 (referenceRadius L ε) u.R ≤ ENNReal.ofReal (A*d^(11/4-η)) →
    ∀ X, IsPoly L 0 X → X.card ≤ 8 →
    let P := noise hs hn (power_interval he) (by exact_mod_cast hl : (1:ℝ) ≤ L) k
    let a := probes u P b X
    let t := referenceRadius L ε
    let S := BMS.Order.Readout.allowance J K₀ A * (L:ℝ)^(-5:ℝ) * d^(11/4-η)
    t^4*‖a 0‖ ≤ S ∧ t^2*‖a 1‖ ≤ S ∧ ‖a 5‖ ≤ S ∧ ∀ j : Fin 3, t^2*‖a (j.castAdd 3 + 2)‖ ≤ S := by
  obtain ⟨κ₀, hκ₀, havg⟩ := taylor_fluctuation hs hr hB hF hn n σ hσ hu
  refine ⟨κ₀, hκ₀, ?_⟩
  intro κ hk κ' hk'
  obtain ⟨K₀, h₀, htaylor⟩ := havg κ hk κ' hk'
  refine ⟨K₀, h₀, ?_⟩
  intro L hl ε he k d c A η J b hJ hb hA hc hd ht₄ hratio u hg hm hreg hf hz X hx h8 P a t S
  obtain ⟨R, hR⟩ := hreg X hx
  let h := activityRadius c d
  let T := (L:ℝ)^(-5:ℝ)
  let M := T * (2*A) * d^(11/4-η)
  have hL : 1 ≤ (L:ℝ) := by exact_mod_cast hl
  have ht : 1 ≤ t := Real.one_le_rpow hL (by linarith [he.1])
  have hh : 0 < h := by unfold h activityRadius; positivity
  have hT : 0 < T := Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _
  have hM : 0 ≤ M := by unfold M; positivity
  have hsize : BMS.Order.zeroFieldNorm n t R +
      ENNReal.ofReal ((t/h)^n) * BMS.Order.fieldNorm n h κ R ≤ ENNReal.ofReal M := by
    rw [hR]
    refine probe_size hT hA hd hratio ?_ ?_
    · exact BMS.Order.Readout.single hl hx (fun Y => BMS.Order.fieldNorm n h κ (u.R Y)) hf
    · exact BMS.Order.Readout.single hl hx (fun Y => BMS.Order.zeroFieldNorm n t (u.R Y)) hz
  obtain ⟨_, hdiff, _, hjet⟩ := htaylor L ε hl he k 0 X hx R h hh
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsize)
  have hbound := hjet.trans (mul_le_mul (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h8) h₀.le))
    hsize zero_le zero_le)
  rw [hR, ← ENNReal.ofReal_mul (by positivity)] at hbound
  rw [hR] at hdiff
  rw [show S = BMS.Order.Readout.cost J * (K₀ * 2^8 * M) by
    unfold S BMS.Order.Readout.allowance M T; ring]
  exact BMS.Order.Readout.bound ho' hl hx h8 hJ hb hg hm ht ht₄ (by positivity) hdiff hbound

end ConformalQFT.Lattice.Mesh
