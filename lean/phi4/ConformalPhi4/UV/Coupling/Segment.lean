import ConformalPhi4.UV.Coupling.Approx
import ConformalPhi4.WardProjectionJet
import ConformalPhi4.WardBoundedTranslation

/-! 在两个样本间移动背景。每个固定混合方向只再用一阶。
凸性保留两个端点的大场调节子。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Coupling
open BMS Tiling JetN
noncomputable section
set_option maxHeartbeats 1800000

variable {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} {h κ B : ℝ} {j : ℕ}
local notation "V" => BMS.Field σ hσ X
local notation "q" => directionNorm σ hσ X

lemma reg_segment (hk : 0 ≤ κ) (x y : V) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    largeReg κ (x+t • (y-x)) ≤ largeReg κ x + largeReg κ y := by
  have hu := gradient_convex.2 (Set.mem_univ x) (Set.mem_univ y) (sub_nonneg.mpr ht.2)
    ht.1 (by ring : 1-t+t=1)
  rw [sub_smul,one_smul,show x-t • x+t • y = x+t • (y-x) by rw [smul_sub]; abel,
    smul_eq_mul,smul_eq_mul] at hu
  have hv : gradientEnergy (x+t • (y-x)) ≤ max (gradientEnergy x) (gradientEnergy y) := by
    refine hu.trans ?_
    calc
      _ ≤ (1-t)*max (gradientEnergy x) (gradientEnergy y) +
          t*max (gradientEnergy x) (gradientEnergy y) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) (sub_nonneg.mpr ht.2))
          (mul_le_mul_of_nonneg_left (le_max_right ..) ht.1)
      _ = _ := by ring
  rcases le_max_iff.mp hv with hx|hy
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hk)).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy hk)).trans
    (le_add_of_nonneg_left (Real.exp_pos _).le)

lemma translated_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℂ}
    (hf : ContDiff ℝ 9 f) (hj : j < 9) (x d : E) (v : Fin j → E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ j f (x+s • d) v)
      (iteratedFDeriv ℝ (j+1) f (x+t • d) (Fin.cons d v)) t := by
  have he := tested_derivative (f := fun y => f (x+y))
    (hf.comp (contDiff_const.add contDiff_id)) hj d v t
  simpa only [iteratedFDeriv_comp_add_left] using he

def jetPrice (h B : ℝ) (j : ℕ) := h^j * ((h^(j+1) / ((j+1).factorial:ℝ))⁻¹ * B)

lemma jet_motion (K : Activity σ hσ X) (hh : 0 < h) (hk : 0 ≤ κ)
    (hB : 0 ≤ B) (hK : fieldNorm h κ K ≤ ENNReal.ofReal B) (hj : j < 9)
    (x y : V) (v : Fin j → V) (hv : ∀ i, q (v i) ≤ h)
    {r : ℝ} (hr : 0 < r) (hx : q (y-x) ≤ r) :
    ‖iteratedFDeriv ℝ j K y v - iteratedFDeriv ℝ j K x v‖ ≤
      r * jetPrice h B j * (largeReg κ x + largeReg κ y) := by
  let f := fun s : ℝ => iteratedFDeriv ℝ j K (x+s • (y-x)) v
  let w : Fin (j+1) → V := Fin.cons (y-x) v
  let R : Fin (j+1) → ℝ := Fin.cons r (fun _ => h)
  have hR (i) : 0 < R i := by cases i using Fin.cases <;> simp [R,hr,hh]
  have hw (i) : q (w i) ≤ R i := by
    cases i using Fin.cases
    · simpa [R,w] using hx
    · simpa [R,w] using hv _
  have hm (s) (hs : s ∈ Set.Icc (0:ℝ) 1) :
      ‖deriv f s‖ ≤ r * jetPrice h B j * (largeReg κ x + largeReg κ y) := by
    rw [(translated_derivative K.smooth hj x (y-x) v s).deriv]
    let z := x+s • (y-x)
    have hb := (fieldJet_le_fieldNorm_mul h κ K z).trans (mul_le_mul_of_nonneg_right hK zero_le)
    rw [← ENNReal.ofReal_mul hB] at hb
    have hu := (Projection.sharp_scale q (iteratedFDeriv ℝ (j+1) K z) hR w hw).trans
      (mul_le_mul_of_nonneg_left (sharp_le_of_fieldJet hh hb hj) zero_le)
    rw [← ENNReal.ofReal_mul (prod_nonneg fun i _ => (hR i).le)] at hu
    have hprod : ∏ i, R i = r * h^j := by simp [R,Fin.prod_univ_succ]
    rw [hprod] at hu
    have hp : 0 < largeReg κ z := Real.exp_pos _
    refine ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hu).trans ?_
    unfold jetPrice
    have hz : largeReg κ z ≤ _ := reg_segment hk x y hs
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (by positivity :
      0 ≤ r * (h^j * ((h^(j+1) / ((j+1).factorial:ℝ))⁻¹ * B))))
    exact le_of_eq (by ring)
  have hu := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := f)
    (fun s _ => (translated_derivative K.smooth hj x (y-x) v s).differentiableAt) hm
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simpa [f] using hu

end
end ConformalPhi4.Flow.FC.UV.Coupling
