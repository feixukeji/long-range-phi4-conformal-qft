import ConformalQFT.TwistRootDomain

/-! The two whole-space estimates, in the same ten-derivative norm as
the moving trajectory. The factor used here does not depend on depth. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open scoped SchwartzMap Real FourierTransform ENNReal
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
attribute [local irreducible] System.run Shell.covariance meshPotential meshQ QEstimate.count

variable {A D κ c g m : ℝ} {L k : ℕ} {S : System}

def quadratic (S : System) (g m : ℝ) (k : ℕ) : Rem := fun X =>
  Q.weighted (X := X) (depth S k) S.L 0 (S.run g m k).g (S.run g m k).m (C S k) (S.run g m k).w

lemma bulk_split (hA : 1 ≤ A) (hu : inStage S g m k A) (hc : CovBound (depth S k) A (C S k))
    (h t κ : ℝ) :
    let Q := quadratic S g m k
    let R := (S.run g m k).R
    let J := bulk S g m k
    BMS.Order.globalFieldNorm 10 S.L 0 0 h κ J ≤
      BMS.Order.globalFieldNorm 10 S.L 0 0 h κ Q + BMS.Order.globalFieldNorm 10 S.L 0 0 h κ R ∧
    BMS.Order.globalZeroNorm 10 S.L 0 0 t J ≤
      BMS.Order.globalZeroNorm 10 S.L 0 0 t Q + BMS.Order.globalZeroNorm 10 S.L 0 0 t R := by
  intro Q R J
  have hm : Odd (depth S k) := S.odd.pow
  have hj (X) (hx : IsPoly S.L 0 X) (r : ℝ) (φ : Patch X) :
      BMS.Order.fieldJet 10 r (J X) φ ≤ BMS.Order.fieldJet 10 r (Q X) φ +
        BMS.Order.fieldJet 10 r (R X) φ := by
    have hq : BMS.Order.StepReg.Reg 10 (meshQ (X := X) (hσ := (by decide : 2 ≤ 6))
        (depth S k) S.L 0 (S.run g m k).g (C S k) (S.run g m k).w) := Mesh.Q.activity 10 hm S.odd.pos 0
      (trace_bound_uniform (X := X) (hσ := by decide) (by decide : 4 ≤ 6)) hA hu.2.1 hc (S.run g m k).g
    have hv := (potential_reg (X := X) (hσ := by decide) 10 hm (by decide : 4 ≤ 6) ∅
      (S.run g m k).g (S.run g m k).m (C S k 0)).neg.exp
    exact BMS.Order.StepReg.jet_add (hq.mul hv).smooth (hu.2.2.2.1 X hx).smooth r φ
  constructor
  · unfold BMS.Order.globalFieldNorm
    refine le_trans ?_ (polymerNorm_add_le ..)
    refine polymerNorm_mono_poly fun X hx => iSup_le fun φ => ?_
    rw [div_eq_mul_inv]
    refine (mul_le_mul_of_nonneg_right (hj X hx h φ) zero_le).trans ?_
    rw [add_mul,← div_eq_mul_inv,← div_eq_mul_inv]
    have hle (f : Patch X → ℂ) :
        BMS.Order.fieldJet 10 h f φ / ENNReal.ofReal (largeReg κ φ) ≤ BMS.Order.fieldNorm 10 h κ f :=
      le_iSup (fun ψ => BMS.Order.fieldJet 10 h f ψ / ENNReal.ofReal (largeReg κ ψ)) φ
    exact add_le_add (hle _) (hle _)
  unfold BMS.Order.globalZeroNorm
  refine le_trans ?_ (polymerNorm_add_le ..)
  exact polymerNorm_mono_poly fun X hx => hj X hx t 0

lemma bulk_bounds (hA : 1 ≤ A) (hD : 0 < D) (h : scales S g k A) (hu : inStage S g m k A)
    (hc : CovBound (depth S k) A (C S k))
    (hq : (S.stage g k).fld (quadratic S g m k) ≤ ENNReal.ofReal (D*(S.stage g k).x^(1/2:ℝ)))
    (hz : (S.stage g k).origin (quadratic S g m k) ≤ ENNReal.ofReal (D*(S.stage g k).x^2)) :
    let s := S.stage g k
    s.fld (bulk S g m k) ≤ ENNReal.ofReal ((D+A)*s.x^(1/2:ℝ)) ∧
    s.origin (bulk S g m k) ≤ ENNReal.ofReal ((D+A)*s.x^2) := by
  intro s
  have hx := h.2.2.1
  have ha := zero_le_one.trans hA
  obtain ⟨h₁,h₂⟩ := bulk_split hA hu hc s.h s.t S.κ
  have hf : s.x^(3/4-ηB) ≤ s.x^(1/2:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 (by norm_num [ηB])
  have ht : s.x^(11/4-ηB) ≤ s.x^2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 (by norm_num [ηB])
  have hp : 0 < s.x := hx.1
  constructor
  · rw [add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
    exact h₁.trans (add_le_add hq (hu.2.2.2.2.1.trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hf ha))))
  rw [add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
  exact h₂.trans (add_le_add hz (hu.2.2.2.2.2.trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ht ha))))

theorem bulk_uniform (hA : 1 ≤ A) (hk : 0 < κ) :
    ∃ c₀ > (0:ℝ), ∀ L : ℕ, 1 ≤ L → ∃ D > (0:ℝ), ∃ x₀ > (0:ℝ),
      ∀ (S : System), S.L = L → S.κ = κ → S.c ≤ c₀ →
      (∀ j, CovBound (depth S j) A (C S j)) → ∀ g m k,
      scales S g k A → inStage S g m k A → (S.stage g k).x ≤ x₀ →
      let s := S.stage g k
      s.fld (bulk S g m k) ≤ ENNReal.ofReal (D*s.x^(1/2:ℝ)) ∧
      s.origin (bulk S g m k) ≤ ENNReal.ofReal (D*s.x^2) := by
  obtain ⟨c₀,hc₀,hq⟩ := meshQ_uniform 10 6 (by decide) A κ hA hk
  refine ⟨c₀,hc₀,fun L hl => ?_⟩
  obtain ⟨D,hD,x₀,hx₀,hb⟩ := hq L hl L 0 (by exact_mod_cast hl)
  refine ⟨D+A,add_pos hD (zero_lt_one.trans_le hA),x₀,hx₀,?_⟩
  intro S hL hκ hcc hc g m k h hu hx
  subst L κ
  have H := couplings h hu hc
  obtain ⟨ht,ht'⟩ := BMS.Order.reference_bounds S.odd.pos h.ep
  have hh := (BMS.Order.radius_fourth h.dp S.c).trans_le (pow_le_pow_left₀ h.cp.le hcc 4)
  obtain ⟨h₁,h₂⟩ := hb (depth S k) S.odd.pow 0 _ _ _ _ _ _ _ h.dp hx H.re H.gnorm H.mnorm
    hu.2.1 (hc k) h.hp hh ht ht'
  exact bulk_bounds hA hD h hu (hc k) h₁ h₂

end
end ConformalQFT.Lattice.Mesh.Quotient
