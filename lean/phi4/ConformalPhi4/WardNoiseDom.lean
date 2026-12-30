import ConformalPhi4.WardJointGlobal
import ConformalPhi4.WardSourceCov

/-! Weighted Gaussian averages. The weight is on the full noise space
and is paid for once, even for a family of many occupied cells. -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Joint
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 900000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {y : Blk} {X Y Z : Finset Blk} {p : ℝ}
local notation "V" => Field σ hσ X
local notation "R" => restrictSmooth σ hσ X

structure Noise (μ : Measure Sm) (r : Sm → ℝ) (b : ℝ) : Prop where
  meas : Measurable r
  mem : MemLp r 2 μ
  nn : 0 ≤ b
  sq : (∫ ζ, (r ζ)^2 ∂μ) ≤ b^2

local instance (x : Blk) : MeasurableSpace (BlockL2 x) := borel _
local instance (x : Blk) : BorelSpace (BlockL2 x) := ⟨rfl⟩

lemma weighted_dom {μ : Measure Sm} {κ h : ℝ} (hk : 0 ≤ κ) (hh : 0 < h)
    {r : Sm → ℝ} (hm : Measurable r)
    (hi : Integrable (fun ζ => |r ζ| * largeReg (2*κ) (R ζ)) μ)
    (F : V → V → ℂ) (hf : ContDiff ℝ 9 (Function.uncurry F)) (hr : ∀ z, Regular (F z))
    {b : ℝ≥0∞} (hb : b ≠ ⊤)
    (hF : ∀ z φ, fieldJet h (F z) φ ≤ b * ENNReal.ofReal (largeReg κ (z+φ))) :
    ∃ K : Sm → Activity σ hσ X, (∀ ζ φ, K ζ φ = (r ζ:ℂ) * F (R ζ) φ) ∧
      SharpDom μ K ∧ ∀ ζ φ t, fieldJet t (K ζ) φ ≤
        ENNReal.ofReal |r ζ| * fieldJet t (F (R ζ)) φ := by
  choose w hw using hr
  let K := fun ζ => (w (R ζ)).smul (r ζ)
  have hjet (ζ φ t) : fieldJet t (K ζ) φ ≤ ENNReal.ofReal |r ζ| * fieldJet t (F (R ζ)) φ := by
    have ht := fieldJet_smul_le (r ζ) (w (R ζ)) t φ
    rw [Real.norm_eq_abs,hw] at ht
    exact ht
  refine ⟨K,?_,SharpDom.of_jet hh ?_ ?_,hjet⟩
  · intro ζ φ
    simp only [K,Activity.smul,hw,Complex.real_smul]
  · intro j hj x
    let (l : Blk) : SecondCountableTopology (BlockL2 l) := Lp.SecondCountableTopology
    have he (ζ) : iteratedFDeriv ℝ j (K ζ) x = (r ζ) • iteratedFDeriv ℝ j (F (R ζ)) x := by
      rw [← hw]
      exact iteratedFDeriv_const_smul_apply' (((w (R ζ)).smooth.of_le (by exact_mod_cast hj)).contDiffAt)
    simp only [he]
    exact hm.aestronglyMeasurable.smul ((continuous_right_jet hf j hj x).comp_aestronglyMeasurable
      (restrictSmooth_measurable σ hσ X).aestronglyMeasurable)
  intro x
  obtain ⟨C,hC,hs⟩ := largeReg_locally_bounded (mul_nonneg zero_le_two hk) x
  refine ⟨_,hs,_,hi.const_mul (b.toReal*C),fun ζ => by unfold largeReg; positivity,fun ζ y hy => ?_⟩
  have hy' : largeReg (2*κ) y ≤ C := hy
  have hg := (largeReg_add_le hk (R ζ) y).trans (mul_le_mul_of_nonneg_left hy' (Real.exp_pos _).le)
  refine (hjet ζ y h).trans ((mul_le_mul_of_nonneg_left ((hF _ _).trans
    (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hg) zero_le)) zero_le).trans_eq ?_)
  rw [ENNReal.ofReal_mul' hC,ENNReal.ofReal_mul
    (mul_nonneg ENNReal.toReal_nonneg hC),ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hb,ENNReal.ofReal_mul (abs_nonneg _)]
  ac_rfl

end
end ConformalPhi4.BMS.Joint
