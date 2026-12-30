import ConformalQFT.MeshEnvelope

/-! Absorption of the mesh extraction bound into the quartic decay of
the single-block potential and the continuous gradient regulator. -/

namespace ConformalQFT.Lattice.Mesh.Contour
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical BMS.Order.Stability QEstimate
open scoped ENNReal ContDiff
open private finite_stable sample_maps sample_mass sample_action sample_quartic
  from ConformalQFT.MeshStability

variable {σ M L n : ℕ} {hσ : 2 ≤ σ} {l : Blk} {C h A B d κ : ℝ} {g m : ℂ}

attribute [local irreducible] BMS.Order.Readout.count

/-- The full-field estimate uses the factor `d`. At the zero field the
fourth moment vanishes and the reference radius is bounded by `L`. -/
lemma absorb (hM : Odd M) (h₁ : 0 < B) (hA : 0 < A) (hC : 0 ≤ C) (hk : 0 < κ)
    (hd : d ∈ Set.Ioc (0:ℝ) 1) (hh : 0 < h) (hr : d*h^4 ≤ 1) (φ : BMS.Field σ hσ {l})
    {u : ℝ} (hs : u ≤ margin n L B A C κ * d ∨ (u ≤ margin n L B A C κ ∧ φ = 0 ∧ h ≤ L)) :
    factor n L B A * u * meshBudget M C h φ ≤
      Real.log 2 + d / 4 * quartic M ∅ φ + κ * gradientEnergy φ := by
  let f := factor n L B A
  let t := margin n L B A C κ
  let a := 2 + (L:ℝ)^4
  have ha : 2 ≤ a := le_add_of_nonneg_right (by positivity)
  have hap := zero_lt_two.trans_le ha
  have hf : 0 ≤ f := factor_nn h₁ hA n L
  have ht : 0 < t := margin_pos h₁ hA hC hk n L
  have hft : f*t ≤ min (1/(4*a)) (κ/(1+C)) := by
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) ht.le).trans_eq ?_
    change (1+f) * (_ / (1+f)) = _
    rw [mul_div_cancel₀ _ (by positivity)]
  have hconst : f*t*a ≤ 1/4 := by
    have h' := (le_div_iff₀ (by positivity)).mp (le_min_iff.mp hft).1
    linarith only [h']
  have hgrad : f*t*C ≤ κ := by
    refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (mul_nonneg hf ht.le)).trans ?_
    exact (le_div_iff₀ (by positivity)).mp (le_min_iff.mp hft).2
  have hfour : f*t ≤ 1/4 :=
    (le_mul_of_one_le_right (mul_nonneg hf ht.le) (one_le_two.trans ha)).trans hconst
  have hQ : 0 ≤ quartic M ∅ φ := by unfold quartic; positivity
  have hG := CubeSobolev.gradient_nn φ
  have hb := meshBudget_pos (h := h) M hC φ
  have hlog : (1:ℝ)/4 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  change f * u * meshBudget M C h φ ≤ _
  rcases hs with hs | ⟨hs,rfl,hl⟩
  · have hscale : d * meshBudget M C h φ ≤ a + C * gradientEnergy φ + d * quartic M ∅ φ := by
      unfold meshBudget
      linarith only [hr, hd.2, ha, mul_le_of_le_one_left (mul_nonneg hC hG) hd.2]
    calc
      _ ≤ f * (t*d) * meshBudget M C h φ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hf) hb.le
      _ = f*t * (d * meshBudget M C h φ) := by ring
      _ ≤ f*t * (a + C * gradientEnergy φ + d * quartic M ∅ φ) :=
        mul_le_mul_of_nonneg_left hscale (mul_nonneg hf ht.le)
      _ ≤ _ := by
        linarith only [hconst, hlog, mul_le_mul_of_nonneg_right hgrad hG,
          mul_le_mul_of_nonneg_right hfour (mul_nonneg hd.1.le hQ)]
  · have hb' : meshBudget M C h (0 : BMS.Field σ hσ {l}) ≤ a := by
      rw [meshBudget_zero hM]
      exact add_le_add one_le_two (pow_le_pow_left₀ hh.le hl 4)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hs hf) hb' hb.le (mul_nonneg hf ht.le)).trans
      ((hconst.trans hlog).trans ?_)
    exact (le_add_of_nonneg_right (mul_nonneg (div_nonneg hd.1.le (by norm_num)) hQ)).trans
      (le_add_of_nonneg_right (mul_nonneg hk.le hG))

/-- The quartic decay of the mesh potential pays for the fourth moment
in the exponential perturbation, leaving the gradient regulator. -/
theorem exp_perturbation (hM : Odd M) (hs : 4 ≤ σ) (hr : d/2 ≤ g.re) (hg : ‖g‖ ≤ 3*d)
    (hm : ‖m‖ ≤ d) {b : ℝ} (hb : |b| ≤ B)
    (hd : 0 < d) (hd' : d ≤ cap n B ^ 4) (hh : 0 < h) (hh' : d*h^4 ≤ cap n B ^ 4)
    (φ : BMS.Field σ hσ {l}) {f : BMS.Field σ hσ {l} → ℂ} (hf : Jets (directionNorm σ hσ {l}) φ h n A f)
    (hsmall : (1 + n * (2:ℝ)^n) * A ≤ Real.log 2 + d/4 * quartic M ∅ φ + κ * gradientEnergy φ) :
    BMS.Order.fieldJet n h (fun ψ => Complex.exp (-meshPotential M ∅ g m b ψ + f ψ)) φ ≤
      ENNReal.ofReal (4 * largeReg κ φ) := by
  obtain ⟨T,hT,he⟩ := sample_maps hM hs (X := {l}) (hσ := hσ) ∅
  have hcard : active M ∅ {l} ≤ 1 :=
    (Finset.card_filter_le ..).trans_eq (Finset.card_singleton _)
  have hv := finite_stable n (directionNorm σ hσ {l}) T hT (by positivity) (N := 1)
    ((sample_mass hM ∅ {l}).trans (Nat.cast_le.mpr hcard)) (le_max_left 1 B)
    hd hd' hr hg hm (hb.trans (le_max_right _ _)) hh hh' φ
    (sample_action he g m b) (sample_quartic he φ)
  have hc : ContDiff ℝ n (fun ψ : BMS.Field σ hσ {l} => Complex.exp (-meshPotential M ∅ g m b ψ)) :=
    (contDiff_infty.mp (potential_smooth hM hs ∅ g m b) n).neg.cexp
  simp_rw [Complex.exp_add]
  refine (QEstimate.jet_mul hh.le hc hf.smooth.cexp φ).trans
    ((mul_le_mul hv (exp_bound hh.le hf) zero_le zero_le).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [pow_one, mul_assoc, ← Real.exp_add]
  calc
    _ ≤ 2 * Real.exp (Real.log 2 + κ * gradientEnergy φ) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hsmall])) zero_le_two
    _ = _ := by rw [Real.exp_add, Real.exp_log zero_lt_two, largeReg]; ring

end ConformalQFT.Lattice.Mesh.Contour
