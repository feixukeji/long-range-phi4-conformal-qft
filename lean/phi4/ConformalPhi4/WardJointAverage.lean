import ConformalPhi4.WardDoubleRate

/-! A two-field average with a crude translation estimate for differentiation
and a separate joint-regulator bound for the final jet. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 650000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {y : Blk} {X Y Z : Finset Blk} {p : ℝ}
open Topology
local notation "V" => Field σ hσ X
local notation "R" => restrictSmooth σ hσ X

lemma continuous_right_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E × E → ℂ} (hf : ContDiff ℝ 9 F) (j : ℕ) (hj : j ≤ 9) (x : E) :
    Continuous (fun z => iteratedFDeriv ℝ j (fun y => F (z,y)) x) := by
  let i := ContinuousLinearMap.inr ℝ E E
  let a := ContinuousMultilinearMap.compContinuousLinearMapL (F := ℂ) (fun _ : Fin j => i)
  have he (z : E) : iteratedFDeriv ℝ j (fun y => F (z,y)) x = a (iteratedFDeriv ℝ j F (z,x)) := by
    let f := fun t : E × E => F ((z,0)+t)
    have h : ContDiff ℝ 9 f := hf.comp (contDiff_const.add contDiff_id)
    have h' : (fun y => F (z,y)) = f ∘ i := by funext y; simp [f,i]
    rw [h',i.iteratedFDeriv_comp_right h x (by exact_mod_cast hj)]
    unfold f
    rw [iteratedFDeriv_comp_add_left,show (z,(0:E))+i x = (z,x) by simp [i]]
    rfl
  simp_rw [he]
  exact a.continuous.comp (((contDiff_nat_iff_continuous_differentiable.mp hf).1 j hj).comp
    (continuous_id.prodMk continuous_const))

local instance (x : Blk) : MeasurableSpace (BlockL2 x) := borel _
local instance (x : Blk) : BorelSpace (BlockL2 x) := ⟨rfl⟩

theorem twoField_dom {μ : Measure Sm} {κ h : ℝ} (hk : 0 ≤ κ) (hh : 0 < h)
    (hi : Integrable (fun ζ => largeReg (2*κ) (R ζ)) μ)
    (F : V → V → ℂ) (hf : ContDiff ℝ 9 (Function.uncurry F)) (hr : ∀ z, Regular (F z))
    {b : ℝ≥0∞} (hb : b ≠ ⊤)
    (hF : ∀ z φ, fieldJet h (F z) φ ≤ b * ENNReal.ofReal (largeReg κ (z+φ))) :
    ∃ K : Sm → Activity σ hσ X, (∀ ζ, (K ζ).toFun = F (R ζ)) ∧ SharpDom μ K := by
  choose w hw using hr
  let K := fun ζ => w (R ζ)
  refine ⟨K,fun ζ => hw _,SharpDom.of_jet hh ?_ ?_⟩
  · intro j hj x
    let (l : Blk) : SecondCountableTopology (BlockL2 l) := Lp.SecondCountableTopology
    simp only [K,hw]
    exact (continuous_right_jet hf j hj x).comp_aestronglyMeasurable
      (restrictSmooth_measurable σ hσ X).aestronglyMeasurable
  intro x
  obtain ⟨C,hC,hs⟩ := largeReg_locally_bounded (mul_nonneg zero_le_two hk) x
  refine ⟨_,hs,_,hi.const_mul (b.toReal*C),fun ζ => by unfold largeReg; positivity,
    fun ζ y hy => ?_⟩
  have hy' : largeReg (2*κ) y ≤ C := hy
  have hg := (largeReg_add_le hk (R ζ) y).trans
    (mul_le_mul_of_nonneg_left hy' (Real.exp_pos _).le)
  change fieldJet h (w (R ζ)) y ≤ _
  rw [hw]
  refine (hF _ _).trans ((mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hg) zero_le).trans_eq ?_)
  rw [mul_comm (largeReg _ _) C,ENNReal.ofReal_mul hC,ENNReal.ofReal_mul
    (mul_nonneg ENNReal.toReal_nonneg hC),ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hb,mul_assoc]

variable {K₁ K₀ Kv CL A κ κ' c γ G e gbar : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D}
  (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
  (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ') (hh : 0 < activityRadius c gbar)

include H hk ha hh in
theorem LocalEstimates.twoField_average (hx : ∀ x ∈ X, x.lev = 0)
    (F : V → V → ℂ) (hf : ContDiff ℝ 9 (Function.uncurry F)) (hr : ∀ z, Regular (F z))
    {b B : ℝ≥0∞} (hb : b ≠ ⊤) (hB : B ≠ ⊤)
    (hF : ∀ z φ, fieldJet (activityRadius c gbar) (F z) φ ≤
      b * ENNReal.ofReal (largeReg κ (z+φ)))
    (hJ : ∀ z φ, fieldJet (activityRadius c gbar) (F z) φ ≤
      B * ENNReal.ofReal (jointReg κ (fluctuationStrength L e κ') z φ)) :
    let f := fun φ => ∫ ζ, F (R ζ) φ ∂M.P
    Regular f ∧ ∀ φ, fieldJet (activityRadius c gbar) f φ ≤
      2^X.card * B * ENNReal.ofReal (largeReg (3*κ) φ) := by
  intro f
  obtain ⟨K,hK,hd⟩ := twoField_dom hk hh (H.largeReg_double hk hx ha) F hf hr hb hF
  have he : f = fun φ => ∫ ζ, K ζ φ ∂M.P := by simp only [f,hK]
  rw [he]
  have ht := H.traceBound hk hx ha
  refine ⟨⟨hd.average ht,rfl⟩,fun φ => ?_⟩
  have h := H.regulator X 0 hx φ
  let a := fun ζ => jointReg κ (fluctuationStrength L e κ') (R ζ) φ
  have hn (ζ) : 0 ≤ a ζ := by unfold a jointReg fluctReg largeReg; positivity
  refine (hd.average_jet ht _ φ).trans ?_
  simp only [hK]
  refine (lintegral_mono (fun ζ => hJ (R ζ) φ)).trans ?_
  rw [lintegral_const_mul' _ _ hB,← ofReal_integral_eq_lintegral_ofReal h.2.2.1
    (Eventually.of_forall hn)]
  refine (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal h.2.2.2.2.2) zero_le).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat,← mul_assoc,mul_comm B]

lemma joint_dilation (ho : Odd L) {κ k d : ℝ} (hk : 0 ≤ κ)
    (hr : 3*κ * (L:ℝ)^(1-2*d) ≤ k)
    (hu : ∀ x ∈ X, up (L := L) x ∈ Z) (hx : ∀ x ∈ X, x.lev = 0)
    (hz : ∀ z ∈ Z, z.lev = 1) (φ : Field σ hσ Z) :
    largeReg (3*κ) (shrinkField ho d hu φ) ≤ largeReg k φ := by
  have h := reg_shrink_le (κ := 3*κ/2) ho (by positivity) (k := k) (d := d)
    (by rw [show 2*(3*κ/2) = 3*κ by ring]; exact hr) hu hx hz φ
  rwa [show 2*(3*κ/2) = 3*κ by ring] at h

end
end ConformalPhi4.BMS
