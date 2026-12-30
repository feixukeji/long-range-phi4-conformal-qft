import ConformalPhi4.BMS.RegulatorMoment

/-! 附录 A 的三个调节子积分界。固定 σ 后可在 L 之前选取阈值。 -/

open MeasureTheory Finset
namespace ConformalPhi4.BMS
open Flow Flow.FC Tiling
noncomputable section

variable {σ L i : ℕ} {hσ : 2 ≤ σ} {K ε : ℝ} {X : Finset Blk}
  {D : CovarianceData K σ L ε}

namespace GaussianSquare

theorem grad_nonneg (φ : Field σ hσ X) : 0 ≤ gradientEnergy φ :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> positivity

theorem mass_nonneg (φ : Field σ hσ X) : 0 ≤ massEnergy φ :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma grad_add (ζ φ : Field σ hσ X) :
    gradientEnergy (ζ + φ) ≤ 2 * gradientEnergy ζ + 2 * gradientEnergy φ := by
  unfold gradientEnergy
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun a _ => ?_
  split
  · simp
  · let u := (ζ.val.ofLp x).ofLp a
    let v := (φ.val.ofLp x).ofLp a
    change ‖u+v‖^2 ≤ 2 * ‖u‖^2 + 2 * ‖v‖^2
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2).trans
      (by nlinarith [sq_nonneg (‖u‖-‖v‖)])

lemma grad_continuous : Continuous (gradientEnergy (σ := σ) (hσ := hσ) (X := X)) := by
  unfold gradientEnergy
  refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun u _ => ?_
  by_cases hu : u.val = 0
  · simp only [if_pos hu]; exact continuous_const
  simp only [if_neg hu]
  exact (((PiLp.continuous_apply _ _ _).comp
    ((PiLp.continuous_apply _ _ _).comp continuous_subtype_val)).norm.pow 2)

lemma mass_continuous : Continuous (massEnergy (σ := σ) (hσ := hσ) (X := X)) := by
  unfold massEnergy
  refine continuous_finsetSum _ fun x _ => ?_
  exact (((PiLp.continuous_apply _ _ _).comp
    ((PiLp.continuous_apply _ _ _).comp continuous_subtype_val)).norm.pow 2)

private lemma transfer {P : Measure Sm} {f g : Sm → ℝ} {A c : ℝ}
    (hg : Integrable g P) (hb : (∫ ζ, g ζ ∂P) ≤ A) (hc : 0 ≤ c)
    (hm : Measurable f) (hp : ∀ ζ, 0 ≤ f ζ) (h : ∀ ζ, f ζ ≤ g ζ * c) :
    Integrable f P ∧ (∫ ζ, f ζ ∂P) ≤ A * c := by
  have hi : Integrable f P := (hg.mul_const c).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun ζ => by rw [Real.norm_of_nonneg (hp ζ)]; exact h ζ)
  refine ⟨hi,(integral_mono hi (hg.mul_const c) h).trans ?_⟩
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hb hc

end GaussianSquare

open GaussianSquare
local instance regBlockMeas (x : Blk) : MeasurableSpace (BlockL2 x) := borel _
local instance regBlockBorel (x : Blk) : BorelSpace (BlockL2 x) := ⟨rfl⟩
local instance regBlockCountable (x : Blk) : SecondCountableTopology (BlockL2 x) :=
  Lp.SecondCountableTopology

set_option maxHeartbeats 800000 in
theorem regulator_bound {κ κ' : ℝ} (hk : 0 < K) (hk₀ : 0 < κ)
    (hk₁ : κ ≤ budget K σ) (hk' : κ' ∈ Set.Ioc 0 κ)
    (hL : 1 ≤ L) (he : 0 < ε) (M : FluctuationLaw D)
    (hX : ∀ x ∈ X, x.lev = i) (φ : Field σ hσ X) :
    let α := fluctuationStrength L ε κ'
    Integrable (fun ζ => largeReg κ (restrictSmooth σ hσ X ζ + φ)) M.P ∧
    Integrable (fun ζ => fluctReg κ α (restrictSmooth σ hσ X ζ)) M.P ∧
    Integrable (fun ζ => jointReg κ α (restrictSmooth σ hσ X ζ) φ) M.P ∧
    (∫ ζ, largeReg κ (restrictSmooth σ hσ X ζ + φ) ∂M.P) ≤
      2 ^ X.card * largeReg (2 * κ) φ ∧
    (∫ ζ, fluctReg κ α (restrictSmooth σ hσ X ζ) ∂M.P) ≤ 2 ^ X.card ∧
    (∫ ζ, jointReg κ α (restrictSmooth σ hσ X ζ) φ ∂M.P) ≤
      2 ^ X.card * largeReg (3 * κ) φ := by
  intro α
  let Z := restrictSmooth σ hσ X
  let β := fluctuationStrength L ε (3*κ)
  have hα : 0 ≤ α := mul_nonneg hk'.1.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hβ : α ≤ β := mul_le_mul_of_nonneg_right (by linarith [hk'.2])
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hβ' := hα.trans hβ
  obtain ⟨hi,hb⟩ := energy_moment (hσ := hσ) M hX hL he hk hk₀ hk₁
  have hz : Measurable Z := restrictSmooth_measurable σ hσ X
  have gm : Measurable (gradientEnergy (σ := σ) (hσ := hσ) (X := X)) := grad_continuous.measurable
  have mm : Measurable (massEnergy (σ := σ) (hσ := hσ) (X := X)) := mass_continuous.measurable
  have hg : Measurable (fun ζ => largeReg κ (Z ζ + φ)) :=
    ((gm.comp (hz.add_const φ)).const_mul κ).exp
  have hf : Measurable (fun ζ => fluctReg κ α (Z ζ)) :=
    (((gm.comp hz).const_mul κ).exp).mul (((mm.comp hz).const_mul α).exp)
  have hj : Measurable (fun ζ => jointReg κ α (Z ζ) φ) :=
    (hg.mul_const (largeReg κ φ)).mul hf
  have h1 := transfer hi hb (c := largeReg (2*κ) φ) (Real.exp_pos _).le hg
    (fun _ => (Real.exp_pos _).le) (fun ζ => by
      change largeReg κ (Z ζ + φ) ≤ fluctReg (3*κ) β (Z ζ) * largeReg (2*κ) φ
      simp only [fluctReg,largeReg,← Real.exp_add,Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left (grad_add (Z ζ) φ) hk₀.le,
        mul_nonneg hβ' (mass_nonneg (Z ζ)),mul_nonneg hk₀.le (grad_nonneg (Z ζ))])
  have h2 := transfer hi hb zero_le_one hf
    (fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (fun ζ => by
      change fluctReg κ α (Z ζ) ≤ fluctReg (3*κ) β (Z ζ) * 1
      simp only [fluctReg,largeReg,mul_one,← Real.exp_add,Real.exp_le_exp]
      exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (grad_nonneg _))
        (mul_le_mul_of_nonneg_right hβ (mass_nonneg _)))
  have h3 := transfer hi hb (c := largeReg (3*κ) φ) (Real.exp_pos _).le hj
    (fun _ => by unfold jointReg fluctReg largeReg; positivity) (fun ζ => by
      change jointReg κ α (Z ζ) φ ≤ fluctReg (3*κ) β (Z ζ) * largeReg (3*κ) φ
      simp only [jointReg,fluctReg,largeReg,← Real.exp_add,Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left (grad_add (Z ζ) φ) hk₀.le,
        mul_le_mul_of_nonneg_right hβ (mass_nonneg (Z ζ))])
  exact ⟨h1.1,h2.1,h3.1,h1.2,h2.2.trans_eq (mul_one _),h3.2⟩

end
end ConformalPhi4.BMS
