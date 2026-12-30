import ConformalQFT.MeshPotential

/-! Taylor control of a background field on a small polymer. The quartic
term uses the retained mesh sites. The regulator on the continuous field
may be restricted to an arbitrary region. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set Filter Topology ConformalPhi4 Flow Flow.FC BMS Tiling
open scoped ENNReal
open private quartic_nonneg scaled_mesh from ConformalQFT.MeshPointwise
open private BMS.Order.scaled_high BMS.Order.scaled_reg from ConformalPhi4.BMS.TaylorField

set_option maxHeartbeats 900000 in
open PointwiseEstimates in
theorem taylor_field (n σ : ℕ) (hs : 4 ≤ σ) (κ γ cmin : ℝ)
    (hk : 0 < κ) (hg : 0 < γ) (hc : 0 < cmin) :
    ∃ A : ℝ, 0 < A ∧ ∀ {L i : ℕ}, 0 < L → ∀ {Z : Finset Blk}, IsPoly L i Z → Z.card ≤ 8 →
    ∀ {M : ℕ}, Odd M → ∀ Y : Finset Site, (1/2:ℝ) ≤ remaining M Y Z → ∀ U : Set E3,
    ∀ {d c : ℝ}, 0 < d → d ≤ 1 → cmin ≤ c →
    ∀ (K : BMS.Order.Activity n σ ((by decide : 2 ≤ 4).trans hs) Z) (H : ℝ), activityRadius c d ≤ H →
    ∀ φ, let h := activityRadius c d
         let size := BMS.Order.zeroFieldNorm n h K + ENNReal.ofReal ((h/H)^n) *
           ⨆ ψ, BMS.Order.fieldJet n H K ψ / ENNReal.ofReal (regulatorOn κ U ψ)
         size ≠ ⊤ → BMS.Order.fieldJet n h K φ ≤ ENNReal.ofReal
           (A * Real.exp (γ*d*quartic M Y φ) * largeReg κ φ) * size := by
  obtain ⟨C, hC, hsob⟩ := cube_sobolev σ hs
  let B := coefficient C κ γ
  have hB : 0 < B := by unfold B coefficient; positivity
  obtain ⟨A, hA, hjet⟩ := BMS.Order.taylor_jet n (B/cmin) (by positivity)
  refine ⟨A, hA, ?_⟩
  intro L i hL Z hp h8 M hM Y hv U d c hd hd' hc' K H hH φ h size hsize
  let E := γ*d*quartic M Y φ + κ*gradientEnergy φ
  have hQ := quartic_nonneg M Y φ
  have hG := GaussianSquare.grad_nonneg φ
  have he : κ*gradientEnergy φ ≤ E := le_add_of_nonneg_left (by positivity)
  have hE := (mul_nonneg hk.le hG).trans he
  have hcp := hc.trans_le hc'
  have hh : 0 < h := by unfold h activityRadius; positivity
  have hdir : directionNorm σ _ Z φ ≤ B/cmin * h * (1+E) := by
    have hb : PositiveBound φ (1 + C * gradientEnergy φ) := by
      intro x a ha y hy
      have hu := hsob φ x a y hy
      rw [if_neg ha, zero_add] at hu
      exact (linearize _).trans (add_le_add_right hu _)
    have ht : d^(1/4:ℝ) * directionNorm σ _ Z φ ≤ B * (1+E) :=
      (scaled_mesh hL hp h8 hM hv ⟨hd, hd'⟩ (by positivity) hb).trans
        (field_linear hC hk hg hd hG hQ)
    refine ((le_div_iff₀' (by positivity : 0 < d^(1/4:ℝ))).mpr ht).trans ?_
    unfold h activityRadius
    rw [Real.rpow_neg hd.le]
    calc
      _ = B/cmin * (cmin * (d^(1/4:ℝ))⁻¹) * (1+E) := by field_simp
      _ ≤ _ := by gcongr
  rw [largeReg, mul_assoc A, ← Real.exp_add]
  refine hjet K φ h H E size hh (hh.trans_le hH) hE hsize hdir le_self_add fun t ht => ?_
  exact BMS.Order.scaled_high K φ h H E (g := regulatorOn κ U) (fun _ => Real.exp_pos _)
    ((regulatorOn_le_large hk.le U _).trans (BMS.Order.scaled_reg φ hk he ht))

end ConformalQFT.Lattice.Mesh
