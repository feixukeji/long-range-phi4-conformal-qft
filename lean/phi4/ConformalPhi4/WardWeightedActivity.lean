import ConformalPhi4.WardAverageJet
import ConformalPhi4.WardSourceStar

/-! §3.1. A weighted translation integral on the canonical Sobolev field space. -/

open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.BMS
noncomputable section
open Flow Flow.FC Tiling

variable {σ L i : ℕ} {hσ : 2 ≤ σ} {Z : Finset Blk} {h B κ : ℝ}
local notation "V" => Field σ hσ Z
local notation "R" => restrictSmooth σ hσ Z
local instance (x : Blk) : MeasurableSpace (BlockL2 x) := borel _
local instance (x : Blk) : BorelSpace (BlockL2 x) := ⟨rfl⟩

lemma largeReg_add_le (hk : 0 ≤ κ) (x y : V) :
    largeReg κ (x+y) ≤ largeReg (2*κ) x * largeReg (2*κ) y := by
  rw [largeReg,largeReg,largeReg,← Real.exp_add,Real.exp_le_exp]
  have hg : gradientEnergy (x+y) ≤ 2*gradientEnergy x + 2*gradientEnergy y := by
    simp only [gradientEnergy,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun z _ => sum_le_sum fun a _ => ?_
    split
    · simp
    · let u := (x.val.ofLp z).ofLp a
      let v := (y.val.ofLp z).ofLp a
      change ‖u+v‖^2 ≤ 2*‖u‖^2 + 2*‖v‖^2
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
        (by nlinarith [sq_nonneg (‖u‖-‖v‖)])
  exact (mul_le_mul_of_nonneg_left hg hk).trans_eq (by ring)

lemma largeReg_locally_bounded (hk : 0 ≤ κ) (x : V) :
    ∃ C ≥ 0, ∀ᶠ y in 𝓝 x, largeReg κ y ≤ C := by
  let b := ‖x‖+1
  let A := ∑ _z : Z, ∑ _a : {a // a ∈ mi σ}, b^2
  refine ⟨Real.exp (κ*A),(Real.exp_pos _).le,?_⟩
  filter_upwards [continuous_norm.continuousAt.eventually
    (gt_mem_nhds (show ‖x‖ < b from lt_add_one _))] with y hy
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hk
  refine sum_le_sum fun z _ => sum_le_sum fun a _ => ?_
  split
  · exact sq_nonneg _
  · exact pow_le_pow_left₀ (norm_nonneg _) ((PiLp.norm_apply_le _ _).trans
      ((PiLp.norm_apply_le y.val z).trans (le_of_lt hy))) 2

def Activity.weightedShift (K : Activity σ hσ Z) (r : Sm → ℝ) (ζ : Sm) : Activity σ hσ Z :=
  (K.shift (R ζ)).smul (r ζ)

namespace Activity
variable (K : Activity σ hσ Z) {r : Sm → ℝ} {μ : Measure Sm}

theorem weightedShift_meas (hm : Measurable r) (j : ℕ) (hj : j ≤ 9) (x : V) :
    AEStronglyMeasurable (fun ζ => iteratedFDeriv ℝ j (K.weightedShift r ζ) x) μ := by
  let (l : Blk) : SecondCountableTopology (BlockL2 l) := Lp.SecondCountableTopology
  have he (ζ) : iteratedFDeriv ℝ j (K.weightedShift r ζ) x =
      (r ζ) • iteratedFDeriv ℝ j K (R ζ + x) := by
    change iteratedFDeriv ℝ j (fun y => (r ζ) • (K.shift (R ζ)) y) x = _
    rw [iteratedFDeriv_const_smul_apply'
      (((K.shift (R ζ)).smooth.of_le (by exact_mod_cast hj)).contDiffAt)]
    simp only [Activity.shift,iteratedFDeriv_comp_add_left]
  simp only [he]
  exact hm.aestronglyMeasurable.smul
    (((contDiff_nat_iff_continuous_differentiable.mp K.smooth).1 j hj).comp_aestronglyMeasurable
      ((restrictSmooth_measurable σ hσ Z).add measurable_const).aestronglyMeasurable)

theorem weightedShift_jet (r : Sm → ℝ) (ζ : Sm) (x : V) (t : ℝ) :
    fieldJet t (K.weightedShift r ζ) x ≤
      ENNReal.ofReal |r ζ| * fieldJet t K (R ζ + x) := by
  have h := fieldJet_smul_le (r ζ) (K.shift (R ζ)) t x
  rw [fieldJet_shift,Real.norm_eq_abs] at h
  exact h

theorem weightedShift_dom (hk : 0 ≤ κ) (hh : 0 < h) (hB : 0 ≤ B)
    (hK : fieldNorm h κ K ≤ ENNReal.ofReal B)
    (hm : Measurable r) (hr : Integrable (fun ζ => |r ζ| * largeReg (2*κ) (R ζ)) μ) :
    SharpDom μ (K.weightedShift r) := by
  apply SharpDom.of_jet hh (K.weightedShift_meas hm)
  intro x
  obtain ⟨C,hC,hs⟩ := largeReg_locally_bounded (mul_nonneg zero_le_two hk) x
  refine ⟨_,hs,_,hr.const_mul (B*C), fun ζ => by unfold largeReg; positivity, fun ζ y hy => ?_⟩
  have hb := (fieldJet_le_fieldNorm_mul h κ K (R ζ + y)).trans
    (mul_le_mul_of_nonneg_right hK zero_le)
  have hy' : largeReg (2*κ) y ≤ C := hy
  have hg := (largeReg_add_le hk (R ζ) y).trans
    (mul_le_mul_of_nonneg_left hy' (Real.exp_pos _).le)
  refine (K.weightedShift_jet r ζ y h).trans ?_
  rw [← ENNReal.ofReal_mul hB] at hb
  refine (mul_le_mul_of_nonneg_left hb zero_le).trans ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hg hB) (abs_nonneg _)).trans_eq (by ring))

end Activity

variable {K₁ K₀ Kv CL A κ' c γ G e gbar p : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D}
namespace LocalEstimates
variable (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
  (hk : 0 ≤ κ) (hz : ∀ z ∈ Z, z.lev = i)

include H hk hz

theorem traceBound (ha : 0 ≤ fluctuationStrength L e κ') : TraceBound σ hσ Z := by
  let C := K₀ * (fluctuationStrength L e κ') ^ (-(↑(1:ℕ):ℝ)/2)
  apply traceBound_of_B2 hk ha (abs_nonneg C)
  intro φ
  exact ((pow_one _).symm.trans_le (H.pointwiseFluctuation Z i hz φ 1 (by decide))).trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (by unfold fluctReg largeReg; positivity))

theorem largeReg_double (ha : 0 ≤ fluctuationStrength L e κ') :
    Integrable (fun ζ => largeReg (2*κ) (R ζ)) M.P := by
  have hg : Measurable (fun ζ => largeReg (2*κ) (R ζ)) := by
    simp only [largeReg_restrictSmooth]
    exact Finset.measurable_prod _ fun z _ => (Real.measurable_exp.comp
      (measurable_const.mul (Finset.measurable_sum _ fun a _ => qI_meas z (pa_meas a))))
  refine (H.regulator Z i hz 0).2.2.1.mono' hg.aestronglyMeasurable
    (Eventually.of_forall fun ζ => ?_)
  unfold jointReg fluctReg largeReg
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  simp only [add_zero, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hp : 0 ≤ gradientEnergy (0 : V) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> simp
  have hp' : 0 ≤ massEnergy (R ζ) := sum_nonneg fun _ _ => sq_nonneg _
  nlinarith

variable (ha : 0 ≤ fluctuationStrength L e κ')
include ha

theorem weighted_dom (K : Activity σ hσ Z) (hh : 0 < h) (hB : 0 ≤ B)
    (hK : fieldNorm h (κ/2) K ≤ ENNReal.ofReal B)
    {r : Sm → ℝ} (hm : Measurable r) (hr : MemLp r 2 M.P) :
    SharpDom M.P (K.weightedShift r) := by
  refine K.weightedShift_dom (div_nonneg hk zero_le_two) hh hB hK hm ?_
  rw [show 2*(κ/2) = κ by ring]
  have hi : Integrable (fun ζ => (largeReg κ (R ζ))^2) M.P := by
    have he (ζ) : (largeReg κ (R ζ))^2 = largeReg (2*κ) (R ζ) := by
      rw [largeReg,largeReg,pow_two,← Real.exp_add]; congr 1; ring
    simp only [he]
    exact H.largeReg_double hk hz ha
  exact (Source.weighted hr le_rfl (fun _ => (Real.exp_pos _).le) hi le_rfl).1

def weightedActivity (K : Activity σ hσ Z) (hh : 0 < h) (hB : 0 ≤ B)
    (hK : fieldNorm h (κ/2) K ≤ ENNReal.ofReal B)
    {r : Sm → ℝ} (hm : Measurable r) (hr : MemLp r 2 M.P) : Activity σ hσ Z :=
  (H.weighted_dom hk hz ha K hh hB hK hm hr).average (H.traceBound hk hz ha)

theorem weightedActivity_apply (K : Activity σ hσ Z) (hh : 0 < h) (hB : 0 ≤ B)
    (hK : fieldNorm h (κ/2) K ≤ ENNReal.ofReal B)
    {r : Sm → ℝ} (hm : Measurable r) (hr : MemLp r 2 M.P) (x : V) :
    H.weightedActivity hk hz ha K hh hB hK hm hr x =
      ∫ ζ, (r ζ : ℂ) * K (R ζ + x) ∂M.P := by
  change (∫ ζ, r ζ • K (R ζ + x) ∂M.P) = _
  simp only [Complex.real_smul]

theorem average_regular (K : Activity σ hσ Z) (hh : 0 < h) (hB : 0 ≤ B)
    (hK : fieldNorm h κ K ≤ ENNReal.ofReal B) :
    ∃ J : Activity σ hσ Z, J.toFun = fun x => ∫ ζ, K (R ζ + x) ∂M.P := by
  have hi : Integrable (fun ζ => |(1:ℝ)| * largeReg (2*κ) (R ζ)) M.P := by
    simp only [abs_one,one_mul]; exact H.largeReg_double hk hz ha
  have hd := K.weightedShift_dom hk hh hB hK (r := fun _ => 1) measurable_const hi
  refine ⟨hd.average (H.traceBound hk hz ha),?_⟩
  funext x
  change (∫ ζ, (1:ℝ) • K (R ζ + x) ∂M.P) = _
  simp only [one_smul]

end LocalEstimates
end
end ConformalPhi4.BMS
