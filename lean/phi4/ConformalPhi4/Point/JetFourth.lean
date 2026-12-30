import ConformalPhi4.Point.JetCalc

/-! 利用五个指数权的精确乘法关系估计四阶差分。
由此避开在场方向与位移参数上同时取高阶导数。 -/
open Finset
namespace ConformalPhi4.Point
noncomputable section
open Flow Flow.FC Tiling BMS
set_option maxHeartbeats 2700000
set_option maxRecDepth 5000

private lemma remainder_identity (a b d f w z s : ℂ)
    (h : a*b*w^6 = s*(d*f)^4) :
    w^7*(a+b-4*(d+f)+(6+z)*w) =
      (s-1+z)*(d*f)^4 +
      (d*f-w^2)^2*((d*f)^2+2*((d*f)*w^2)+3*w^4) -
      z*((d*f-w^2)*((d*f)^2+w^4)*(d*f+w^2)) +
      (4*((d-w)*(f-w))-(a-w)*(b-w))*w^6 := by
  linear_combination h

def jetFourthPrice (B J K : ℝ) :=
  let p := B*B
  let q := J*B+B*J
  K^2*p^4 + q^2*(p^2+2*(p*B^2)+3*B^4) +
    K*(q*(p^2+B^4)*(p+B^2)) + (4*(J*J)+J*J)*B^6

variable {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} {ε t B J K z : ℝ}
  {w a b d f : BMS.Field σ hσ X → ℂ}

lemma jetFourthPrice_nn (hb : 0 ≤ B) (hj : 0 ≤ J) (hk : 0 ≤ K) :
    0 ≤ jetFourthPrice B J K := by unfold jetFourthPrice; dsimp; positivity

lemma exp_rest (hz : |z| ≤ K*ε) (hK : K*ε ≤ 1) :
    ‖Complex.exp (-(z:ℂ)) - 1 + z‖ ≤ K^2 * ε^2 := by
  have h : ‖-(z:ℂ)‖ ≤ K*ε := by simpa
  have h' := Complex.norm_exp_sub_one_sub_id_le (h.trans hK)
  rw [sub_neg_eq_add] at h'
  rw [← mul_pow]
  exact h'.trans (pow_le_pow_left₀ (norm_nonneg _) h 2)

theorem fourth_jet (ht : 0 ≤ t)
    (hw : AtZero t B w) (ha : AtZero t B a) (hb : AtZero t B b)
    (hd : AtZero t B d) (hf : AtZero t B f)
    (ha' : AtZero t (J*ε) (a-w)) (hb' : AtZero t (J*ε) (b-w))
    (hd' : AtZero t (J*ε) (d-w)) (hf' : AtZero t (J*ε) (f-w))
    (hz : |z| ≤ K*ε) (hK : K*ε ≤ 1)
    (h : ∀ x, a x * b x * w x ^ 6 = Complex.exp (-(z:ℂ)) * (d x*f x)^4)
    (hw' : AtZero t (1/2) (w^7-1)) :
    AtZero t (2*jetFourthPrice B J K * ε^2)
      (a+b-(4:ℝ) • (d+f)+(6+z) • w) := by
  let p := d*f
  let q := p-w^2
  let u := Complex.exp (-(z:ℂ)) - 1 + z
  have h₁ := hd.mul hf ht
  have h₂ : AtZero t (J*ε*B+B*(J*ε)) q := by
    have he : q = (d-w)*f + w*(f-w) := by unfold q p; ring
    rw [he]
    exact (hd'.mul hf ht).add (hw.mul hf' ht)
  have h₃ := ((AtZero.const (X := X) (hσ := hσ) t u).mono (exp_rest hz hK)).mul (h₁.pow 4 ht) ht
  have h₄ := (h₂.pow 2 ht).mul (((h₁.pow 2 ht).add
    ((h₁.mul (hw.pow 2 ht) ht).smul 2 ht)).add ((hw.pow 4 ht).smul 3 ht)) ht
  have h₅ := ((AtZero.const (X := X) (hσ := hσ) t z).mono
    (show ‖(z:ℂ)‖ ≤ K*ε by simpa)).mul
    ((h₂.mul ((h₁.pow 2 ht).add (hw.pow 4 ht)) ht).mul (h₁.add (hw.pow 2 ht)) ht) ht
  have h₆ := (((hd'.mul hf' ht).smul 4 ht).sub (ha'.mul hb' ht)).mul (hw.pow 6 ht) ht
  have h₇ := (((h₃.add h₄).sub h₅).add h₆)
  have hv := ((ha.add hb).sub ((hd.add hf).smul 4 ht)).add (hw.smul (6+z) ht)
  rw [mul_assoc]
  refine AtZero.cancel ht hw' hv ?_
  refine (show ∀ {v w : BMS.Field σ hσ X → ℂ} {a b : ℝ}, AtZero t a v → a ≤ b → v = w → AtZero t b w from fun h he eq => eq ▸ h.mono he) h₇ ?_ ?_
  · unfold jetFourthPrice
    dsimp only
    norm_num
    exact le_of_eq (by ring)
  · funext x
    simp only [u,q,p,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.pow_apply,
      Complex.real_smul,Complex.ofReal_ofNat,Complex.ofReal_add]
    exact (remainder_identity _ _ _ _ _ _ _ (h x)).symm

end
end ConformalPhi4.Point
