import ConformalPhi4.Point.FullReg

/-! 真实平移势的四阶恒等式。先逐块取差分，再用半开立方体
铺满空间，将四次系数识别为全带卷积的四次积分。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Point
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume BMS Dynamics FSp Limit Tiling
open Dynamics.Frame Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 5600
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ C B : ℝ} {A : D.Dynamics P ε} {U : PairPlan P}
  {F : Dynamics.Frame A g μ C B} {ν : Law} {r m : ℕ}

lemma shift_eval (A : D.Dynamics P ε) (n m : ℕ) (t : ℝ) (x : E3) :
    (allShift A n m (fixedTest D t):E3 → ℝ) x = t * fullMean A n m (euclid x) := by
  rw [allShift,Initial.smear_eq,fullMean,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_left_comm ..)

lemma full_grid (A : D.Dynamics P ε) (hr : (P.L:ℝ)^m + 2 ≤ (r:ℝ)) (n : ℕ) :
    (∑ x : EndPoint.blocks r, ∫ y in cb x.val, fullMean A n m (euclid y) ^ 4) =
      ∫ y, fullMean A n m y ^ 4 := by
  let V := fun y => fullMean A n m (euclid y) ^ 4
  have hi : Integrable V :=
    (((full_cont A n m).comp euclid.continuous).pow 4).integrable_of_hasCompactSupport
      ((Initial.power_cpt (full_cs A n m) (by decide : 4 ≠ 0)).comp_homeomorph euclid.toHomeomorph)
  have ht := (grid_cells V hi).tsum_eq
  have he : (∫ x, V x) = ∫ y, fullMean A n m y ^ 4 := by
    rw [← int_R3]; rfl
  rw [← he,← ht,tsum_eq_sum (s := Tiling.box 0 r)]
  · have hh : Function.Injective (Blk.mk 0) := fun _ _ e => congrArg Blk.pos e
    have h := sum_attach (EndPoint.blocks r) (fun x => ∫ y in cb x, V y)
    rw [EndPoint.blocks,sum_image hh.injOn] at h
    exact h
  intro z hz
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem (cb_meas (Blk.mk 0 z))] with y hy
  have hx : (P.L:ℝ)^m + 1 < ‖y‖ := by
    by_contra! h
    apply hz
    refine Tiling.mem_box.mpr fun i => ?_
    rw [Pi.zero_apply,sub_zero]
    have hv : |y i| ≤ ‖y‖ := norm_le_pi_norm y i
    have hb := abs_le.mp (mem_cube.mp (cb_sub_cube hy) i)
    change -(1 / 2 : ℝ) ≤ y i - ↑(z i) ∧ y i - ↑(z i) ≤ 1/2 at hb
    have ht : |(z i:ℝ)| ≤ r := by
      rw [abs_le]
      have := abs_le.mp hv
      constructor <;> linarith
    exact_mod_cast ht
  have hw : fullMean A n m (euclid y) = 0 := by
    rw [← one_mul (fullMean ..),← shift_eval,allShift_value]
    refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
    by_cases hy : (fixedTest D 1 ∘ euclid) x = 0
    · exact mul_eq_zero_of_left hy _
    have hy' := Metric.mem_closedBall.mp (fixed_support D 1 (subset_tsupport _ hy))
    rw [dist_zero_right] at hy'
    have hy'' : ‖x‖ ≤ ‖euclid x‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      fun i => PiLp.norm_apply_le (euclid x) i
    have ht := norm_add_le (y-x) x
    rw [sub_add_cancel] at ht
    exact mul_eq_zero_of_right _ (allBand_support A n m _ (by linarith))
  simp only [V,hw,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,Pi.zero_apply]

variable {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}

def wickTerm (a b : ℂ) (c : ℝ) (y : ℝ) : ℂ :=
  a * (wick4 c y : ℂ) + b * (wick2 c y : ℂ)

lemma wick_five (a b : ℂ) (c y z : ℝ) :
    let p := fun t : ℝ => wickTerm a b c (t*z+y)
    p 1 + p (-1) - 4 * (p (1/2) + p (-(1/2))) + 6*p 0 = (3/2)*a*(z^4:ℝ) := by
  simp only [wickTerm,wick4,wick2]
  push_cast
  ring

def fourthC (u : ℝ → ℂ) := u 1 + u (-1) - 4 * (u (1/2) + u (-(1/2))) + 6*u 0

lemma wick_int (a b : ℂ) (c : ℝ) (x : X) (φ : BMS.Field σ hσ X) :
    IntegrableOn (fun y => wickTerm a b c (Wick.evaluate x y φ)) (cb x.val) := by
  have ht := ((fieldHasTraces φ).1 x (zeroIndex 2)).1
  apply IntegrableOn.mono_set _ cb_sub_cube
  apply ContinuousOn.integrableOn_compact (cube_compact x.val.pos)
  unfold wickTerm Wick.evaluate wick4 wick2
  fun_prop

lemma wick_integral (a b : ℂ) (c : ℝ) (x : X) (φ : BMS.Field σ hσ X)
    (H : ℝ → Sm) (z : E3 → ℝ) (hH : ∀ t y, (H t:E3 → ℝ) y = t*z y) :
    let p := fun t y => wickTerm a b c (Wick.evaluate x y (restrictSmooth σ hσ X (H t) + φ))
    fourthC (fun t => ∫ y in cb x.val, p t y) = (3/2)*a*((∫ y in cb x.val, z y ^ 4 : ℝ):ℂ) := by
  intro p
  have hi (t) : Integrable (p t) (volume.restrict (cb x.val)) := wick_int ..
  erw [fourthC,← integral_add (hi 1) (hi (-1)),← integral_add (hi (1/2)) (hi (-(1/2))),
    ← integral_const_mul,← integral_const_mul,
    ← integral_sub ((hi 1).add (hi (-1))) (((hi (1/2)).add (hi (-(1/2)))).const_mul 4),
    ← integral_add (((hi 1).add (hi (-1))).sub (((hi (1/2)).add (hi (-(1/2)))).const_mul 4))
      ((hi 0).const_mul 6),← integral_complex_ofReal,← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (cb_meas x.val)] with y hy
  simp only [p,Pi.add_apply,Pi.sub_apply,Wick.eval_add _ _ _ (cb_sub_cube hy),hH]
  exact wick_five a b c (Wick.evaluate x y φ) (z y)


lemma wick_sum (a b : ℂ) (c : ℝ) (φ : BMS.Field σ hσ X)
    (H : ℝ → Sm) (z : E3 → ℝ) (hH : ∀ t y, (H t:E3 → ℝ) y = t*z y) :
    fourthC (fun t => potential Set.univ a b c (φ + restrictSmooth σ hσ X (H t))) =
      (3/2)*a*((∑ x : X, ∫ y in cb x.val, z y ^ 4 : ℝ):ℂ) := by
  simp_rw [add_comm φ,potential,Set.univ_inter]
  rw [fourthC,Complex.ofReal_sum]
  simp only [← sum_add_distrib,← sum_sub_distrib,Finset.mul_sum]
  exact sum_congr rfl fun x _ => wick_integral a b c x φ H z hH

def blockPotential (A : D.Dynamics P ε) (g μ : ℝ) (n m r : ℕ) (t : ℝ)
    (φ : BMS.Field A.S.rg.σ A.S.rg.hσ (EndPoint.blocks r)) :=
  EndPoint.potentialAt A g μ n (EndPoint.blocks r) (φ +
    restrictSmooth A.S.rg.σ A.S.rg.hσ (EndPoint.blocks r) (allShift A n m (fixedTest D t)))

lemma potential_five (A : D.Dynamics P ε) (g μ : ℝ) (n : ℕ)
    (hr : (P.L:ℝ)^m+2 ≤ (r:ℝ)) (φ : BMS.Field A.S.rg.σ A.S.rg.hσ (EndPoint.blocks r)) :
    fourthC (fun t => blockPotential A g μ n m r t φ) =
      (((3/2)*mainCoefficient A g μ n m : ℝ):ℂ) := by
  have h := wick_sum (A.input g μ n).g (A.input g μ n).m ((A.J.D.C:E3 → ℝ) 0) φ
    (fun t => allShift A n m (fixedTest D t)) (fun y => fullMean A n m (euclid y))
    (shift_eval A n m)
  rw [full_grid A hr n] at h
  refine h.trans ?_
  unfold mainCoefficient
  push_cast
  rw [Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (A.input_real g μ n).1),mul_assoc]

def bareSeed (A : D.Dynamics P ε) (g μ : ℝ) (n m r : ℕ) (t : ℝ) :=
  Initial.translate A (allShift A n m (fixedTest D t))
    (baseUnit A g μ n (EndPoint.blocks r))

lemma bare_at (A : D.Dynamics P ε) (g μ : ℝ) (n m r : ℕ) (t : ℝ)
    (φ : BMS.Field A.S.rg.σ A.S.rg.hσ (EndPoint.blocks r)) :
    bareSeed A g μ n m r t (EndPoint.blocks r) φ =
      Complex.exp (-blockPotential A g μ n m r t φ) := by
  rw [bareSeed,Initial.translate,baseUnit,BMS.Unit.pureWeight,if_pos rfl,
    blockPotential,EndPoint.potentialAt,← Projection.cells_product]
  exact prod_congr rfl fun i hi => by
    rw [BMS.Unit.cell,dif_pos hi,singleWeight,dif_pos hi]
    rfl

lemma bare_five (A : D.Dynamics P ε) (g μ : ℝ) (n : ℕ)
    (hr : (P.L:ℝ)^m+2 ≤ (r:ℝ)) (φ : BMS.Field A.S.rg.σ A.S.rg.hσ (EndPoint.blocks r)) :
    let w := fun t => bareSeed A g μ n m r t (EndPoint.blocks r) φ
    w 1 * w (-1) * w 0 ^ 6 = Complex.exp (-(((3/2)*mainCoefficient A g μ n m : ℝ):ℂ)) *
      (w (1/2)*w (-(1/2)))^4 := by
  dsimp only
  simp only [bare_at,← Complex.exp_add,← Complex.exp_nat_mul]
  rw [← potential_five A g μ n hr φ,fourthC]
  congr 1
  push_cast
  ring

end
end ConformalPhi4.Point
