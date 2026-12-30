import ConformalPhi4.WardJointProduct

/-! Estimates for the two kinds of fine labels in a stretched fluctuation. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 650000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {y : Blk} {X Y Z : Finset Blk} {p : ℝ}
namespace Joint
variable {h κ α : ℝ}

lemma jet_of_joint {F : Kernel σ hσ X} {b : ℝ≥0∞}
    (hF : jointNorm h κ α F ≤ b) (ζ φ : Field σ hσ X) :
    fieldJet h (F ζ) φ ≤ b * ENNReal.ofReal (jointReg κ α ζ φ) := by
  have hp : 0 < jointReg κ α ζ φ := by unfold jointReg fluctReg largeReg; positivity
  exact (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp
    ((le_iSup₂ (f := fun z x => fieldJet h (F z) x / ENNReal.ofReal (jointReg κ α z x)) ζ φ).trans hF)

theorem translation (hk : 0 ≤ κ) (ha : 0 ≤ α) {K : Activity σ hσ X}
    (hf : fieldNorm h κ K ≠ ⊤) :
    Bound h κ α (fun ζ => (K.shift ζ).toFun) (fieldNorm h κ K) := by
  refine ⟨K.smooth.comp (contDiff_fst.add contDiff_snd),fun ζ => ⟨K.shift ζ,rfl⟩,
    hf,⟨_,hf,fun ζ φ => ?_⟩,jet_of_joint (jointNorm_shift _ hk ha K)⟩
  rw [fieldJet_shift]
  exact fieldJet_le_fieldNorm_mul _ _ _ _

lemma jet_sub {f g : Field σ hσ X → ℂ} (hf : Regular f) (hg : Regular g)
    (h : ℝ) (φ : Field σ hσ X) :
    fieldJet h (fun ψ => f ψ - g ψ) φ ≤ fieldJet h f φ + fieldJet h g φ := by
  obtain ⟨K,rfl⟩ := hf
  obtain ⟨J,rfl⟩ := hg
  have h₁ := fieldJet_add_le K (J.smul (-1:ℂ)) h φ
  have h₂ := fieldJet_smul_le (-1:ℂ) J h φ
  rw [norm_neg,norm_one,ENNReal.ofReal_one,one_mul] at h₂
  simpa only [Activity.add,Activity.smul,smul_eq_mul,neg_one_mul,sub_eq_add_neg] using
    h₁.trans (add_le_add le_rfl h₂)

lemma cap {l : Blk} {g t : ℝ} (hg : 0 < g)
    {f : Field σ hσ {l} → ℂ} (hf : StablePotential h t g (blockRegion {l}) f)
    (φ : Field σ hσ {l}) : fieldJet h (fun ψ => Complex.exp (-f ψ)) φ ≤ 2 := by
  have hq : 0 ≤ quarticOn (blockRegion {l}) φ :=
    sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
  have ht := (stableJet hf φ).trans (ENNReal.ofReal_le_ofReal
    (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) hq))))
  simpa only [card_singleton,pow_one,ENNReal.ofReal_ofNat] using ht

end Joint

variable {K₁ K₀ Kv CL A κ κ' c γ G e gbar : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D}
  (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
  (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ') (hh : 0 < activityRadius c gbar)
variable {ho : Odd L} {u : StepInput σ hσ} {K w : ∀ X, Activity σ hσ X}
  (T : StepLine M ho u K w y)
  (hg : 0 < gbar) (hc : InCouplingRange A gbar (1/6) u.g u.m)

include H hk ha hg hc in
theorem StepLine.joint_P (τ : ℂ) (l : Blk) (hl : l.lev = 0) :
    Joint.Bound (activityRadius c gbar) κ (fluctuationStrength L e κ')
      (fun ζ => (T.stretchP τ l ζ).toFun)
      (ENNReal.ofReal ‖τ‖ * ENNReal.ofReal (CL*gbar^(1/4:ℝ))) := by
  let h := activityRadius c gbar
  let V := Field σ hσ {l}
  let f := fun ψ : V => Complex.exp (-potential Set.univ u.g u.m ((D.C:E3 → ℝ) 0) ψ)
  let g := fun ψ : V => Complex.exp (-potential Set.univ u.g u.m (ctAt L e D.cov) ψ)
  have hz : ∀ x ∈ ({l} : Finset Blk), x.lev = 0 := by simpa using hl
  have ht := H.traceBound hk hz ha
  have hf : Regular f := (ht.potential_regular MeasurableSet.univ _ _ _).neg.exp
  have hg' : Regular g := (ht.potential_regular MeasurableSet.univ _ _ _).neg.exp
  have hs := H.stability _ _ hz (blockRegion {l}) (region_meas _) (Set.Subset.refl _) _ _ hc
  obtain ⟨h₁,h₂,_⟩ := hs
  rw [potential_full] at h₁ h₂
  have hf' (ψ) : fieldJet h f ψ ≤ 2 := Joint.cap hg h₁ ψ
  have hg'' (ψ) : fieldJet h g ψ ≤ 2 := by
    unfold g ctAt scalingDimension
    rw [show -(2*((3-e)/4)) = -(3-e)/2 by ring]
    exact Joint.cap hg h₂ ψ
  have he (ζ : V) : (T.P l ζ).toFun = fun ψ => f (ζ+ψ) - g ψ := funext (T.localP l hl ζ)
  refine ⟨?_,fun ζ => ⟨T.stretchP τ l ζ,rfl⟩,ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top,⟨ENNReal.ofReal ‖τ‖ * 4,by finiteness,?_⟩,?_⟩
  · have hF : ContDiff ℝ 9 f := hf.fixed.smooth 0
    have hG : ContDiff ℝ 9 g := hg'.fixed.smooth 0
    change ContDiff ℝ 9 (fun x : V × V => τ • (T.P l x.1) x.2)
    simp_rw [he]
    exact ((hF.comp (contDiff_fst.add contDiff_snd)).sub (hG.comp contDiff_snd)).const_smul τ
  · intro ζ φ
    have hu : fieldJet h (T.P l ζ) φ ≤ 4 := by
      rw [he]
      refine (Joint.jet_sub (hf.shift ζ) hg' h φ).trans ?_
      obtain ⟨J,hJ⟩ := hf
      have hx : fieldJet h (fun ψ => f (ζ+ψ)) φ = fieldJet h f (ζ+φ) := by
        rw [← hJ]; exact fieldJet_shift h J ζ φ
      rw [hx]
      exact (add_le_add (hf' _) (hg'' _)).trans (by norm_num)
    have hreg : 1 ≤ largeReg κ (ζ+φ) := Real.one_le_exp (mul_nonneg hk
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> simp))
    exact (fieldJet_smul_le τ (T.P l ζ) h φ).trans
      ((mul_le_mul_of_nonneg_left hu zero_le).trans
        (le_mul_of_one_le_right zero_le (ENNReal.one_le_ofReal.mpr hreg)))
  · exact Joint.jet_of_joint ((T.stretchP_bound h (referenceRadius L e) κ
      (fluctuationStrength L e κ') τ l).1.trans (mul_le_mul_of_nonneg_left
        (T.local_bounds H hc l hl).1 zero_le))

end
end ConformalPhi4.BMS
