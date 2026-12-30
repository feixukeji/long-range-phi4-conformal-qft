import ConformalPhi4.Point.Stationary
import ConformalPhi4.Limit.Jensen

/-! 场反号不变性与奇数阶矩。 -/
open MeasureTheory Filter
namespace ConformalPhi4.Point
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Limit Volume

def flipTest : Test →L[ℝ] Test := -ContinuousLinearMap.id ℝ Test

variable {D : DCutoff} {Δ g μ : ℝ} {L n m q : ℕ} {ν : Law}

lemma flip_apply (φ : Field R3) (f : Test) : act flipTest φ f = -φ f := map_neg φ f

theorem cut_flip (hL : 1 ≤ L) (hg : 0 < g) (h : D.IsCut Δ g μ L n m q ν) :
    Invariant ν flipTest := by
  have : IsProbabilityMeasure ν := by obtain ⟨_,_,_,_,_,_,hp,_⟩ := h; exact hp
  refine Invariant.of_lap (cut_exp hL hg h) fun f hf => ?_
  obtain ⟨γ,law⟩ := D.exists_gaussian Δ hL (n+m) q
  have hΛ : 0 < (L:ℝ)^n := pow_pos (by exact_mod_cast hL : 0 < (L:ℝ)) _
  have hm := (gibbs_integrable hL hg law μ (side L (n+m) q)
    (bareSource_BC hΛ Δ hf)).aestronglyMeasurable
  have hm' : Measurable (fun φ : Sm => -φ) := measurable_neg
  rw [← gaussian_even law] at hm
  have hf' : HasCompactSupport (flipTest f) := hf.neg
  unfold Abstract.lap
  rw [(cut_laplace hL hg h law hf').2,(cut_laplace hL hg h law hf).2]
  congr 1
  conv_rhs => rw [← gaussian_even law,integral_map hm'.aemeasurable hm]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  have he (x : R3) : eval (-φ) x = -eval φ x := rfl
  simp only [gibbs,V_even,bareSource_smear hΛ,he,show flipTest f = -f from rfl,
    neg_apply,mul_neg,neg_mul]

theorem even_law (hL : 1 ≤ L) (hg : 0 < g) (hl : D.IsLimit Δ g μ L ν) :
    Invariant ν flipTest := Invariant.limit hl fun h => cut_flip hL hg h

theorem odd_zero (h : Invariant ν flipTest) (hn : Odd n) (f : Fin n → Test) :
    (∫ φ, ∏ i, φ (f i) ∂ν) = 0 := by
  let F := fun φ : Field R3 => ∏ i, φ (f i)
  have hm : Measurable F :=
    Finset.measurable_prod _ fun i _ => (FieldBorel.cont_ev (f i)).measurable
  have ha (φ) : F (act flipTest φ) = -F φ := by
    simp only [F,flip_apply,Finset.prod_neg,Finset.card_univ,Fintype.card_fin,hn.neg_one_pow,
      neg_one_mul]
  have he : (∫ φ, F (act flipTest φ) ∂ν) = ∫ φ, F φ ∂ν := by
    rw [← integral_map (act_meas flipTest).aemeasurable hm.aestronglyMeasurable,
      show ν.map (act flipTest) = ν from h]
  simp only [ha,integral_neg] at he
  change (∫ φ, F φ ∂ν) = 0
  linarith

end
end ConformalPhi4.Point
