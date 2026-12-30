import ConformalQFT.TwistRootDomain

/-! Uniform one-block bounds on the moving box. Here the mass part of
the joint regulator uses the same coefficient as the gradient part
before rescaling, and its lower bound may depend on `L`. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 5500
attribute [local irreducible] System.run Shell.covariance meshPotential

variable {A κ : ℝ}

lemma active_bound {M : ℕ} (l : Blk) (x : Patch {l}) {d : ℝ} (hd : 0 < d) :
    (2:ℝ)^active M ∅ {l} * Real.exp (-(d/4) * quartic M ∅ x) ≤ 2 := by
  have h : active M ∅ {l} ≤ 1 := (Finset.card_filter_le ..).trans_eq (Finset.card_singleton _)
  have hq : 0 ≤ quartic M ∅ x := by unfold quartic; positivity
  exact (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) hq))).trans
    ((pow_le_pow_right₀ one_le_two h).trans_eq (pow_one _))

theorem weights_uniform (hA : 1 ≤ A) (hk : 0 < κ) :
    ∃ c₀ > (0:ℝ), ∀ L : ℕ, 1 ≤ L → ∃ P > (0:ℝ), ∃ x₀ > (0:ℝ),
      ∀ (S : System), S.L = L → S.κ = κ → S.c ≤ c₀ →
      (∀ j, CovBound (depth S j) A (C S j)) → ∀ g m k,
      scales S g k A → inStage S g m k A → (S.stage g k).x ≤ x₀ →
      let s := S.stage g k
      (∀ l u, BMS.Order.fieldJet 10 s.h (baseWeight S g m k l) u ≤ ENNReal.ofReal 2) ∧
      ∀ l, BMS.Order.jointNorm 10 s.h κ (fluctuationStrength L S.ε κ)
        (changeWeight S g m k l) ≤ ENNReal.ofReal (P*s.x^(1/4:ℝ)) := by
  obtain ⟨c₁,hc₁,x₁,hx₁,hv⟩ := Mesh.stable_radius 10 A hA
  obtain ⟨c₂,hc₂,hp⟩ := Mesh.difference_uniform 10 6 (by decide) A hA
  refine ⟨min c₁ c₂,lt_min hc₁ hc₂,fun L hl => ?_⟩
  have hL : (1:ℝ) ≤ L := by exact_mod_cast hl
  have hLp := zero_lt_one.trans_le hL
  obtain ⟨P,hP,x₂,hx₂,hp'⟩ := hp κ (κ*(L:ℝ)^(-2:ℝ)) L hk (by positivity) hL
  refine ⟨P,hP,min x₁ x₂,lt_min hx₁ hx₂,?_⟩
  intro S hle hκ hcc hc g m k h hu hx s
  subst L κ
  have H := couplings h hu hc
  have hh {b} (hb : S.c ≤ b) : s.x * s.h^4 ≤ b^4 :=
    (BMS.Order.radius_fourth h.dp S.c).trans_le (pow_le_pow_left₀ h.cp.le hb 4)
  obtain ⟨ht,ht'⟩ := BMS.Order.reference_bounds S.odd.pos h.ep
  have hα := (BMS.Order.fluctuation_strength_bounds S.odd.pos h.ep ⟨hk,le_rfl⟩).1
  constructor
  · intro l x
    exact (hv (by decide : 4 ≤ 6) (H := depth S k) S.odd.pow ∅ _ _ _ _ _ h.dp
      (hx.trans (min_le_left ..)) H.re H.gnorm H.mnorm H.scaled h.hp (hh (hcc.trans (min_le_left ..))) x).trans
        (ENNReal.ofReal_le_ofReal (active_bound l x h.dp))
  intro l
  exact (hp' (depth S k) S.odd.pow l _ _ _ _ _ _ _ _ h.dp (hx.trans (min_le_right ..))
    H.re H.gnorm H.mnorm H.cov H.scaled h.hp (hh (hcc.trans (min_le_right ..))) ht ht' hα).1

end
end ConformalQFT.Lattice.Mesh.Quotient
