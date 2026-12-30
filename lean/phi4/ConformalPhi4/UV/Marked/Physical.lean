import ConformalPhi4.UV.Marked.Partition
import ConformalPhi4.UV.Marked.Bands
import ConformalPhi4.Volume.Variance

/-! 以观察长度为单位写出确定背景。对比两侧时，导数可以
全部放到检验函数上。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
open Finset
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {W : Thresholds P} {w : Weights} {H : Ready W w e} {O : Orbit P e}
variable {D : DCutoff} {J : O.S.rg.Shell} {f : Test}

lemma bands_symm (O : Orbit P e) (i : ℕ) (x : E3) :
    Aux.bands O.S.D P.L i (-x) = Aux.bands O.S.D P.L i x := by
  have h := Aux.expectation O i 0 x
  have h' := Aux.expectation O i x 0
  rw [zero_sub] at h
  rw [sub_zero] at h'
  rw [← h,← h']
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm ..)

lemma bands_zero (O : Orbit P e) (i : ℕ) (x : E3) (hx : (P.L:ℝ)^i ≤ ‖x‖) :
    Aux.bands O.S.D P.L i x = 0 := by
  refine sum_eq_zero fun k hk => mul_eq_zero_of_right _ ?_
  rw [← show ((O.J k).D.Γ : E3 → ℝ) = noiseGamma O.S.D P.L k from O.norm.gamma k]
  apply (O.J k).D.support
  refine le_trans ?_ (toLp_ge _)
  have hl := zero_lt_one.trans P.L1
  change (P.L:ℝ) ≤ _
  rw [norm_smul,Real.norm_of_nonneg (by positivity),le_inv_mul_iff₀ (pow_pos hl _),← pow_succ]
  exact (pow_le_pow_right₀ P.L1.le (mem_range.mp hk)).trans hx

def physicalKernel (H : Ready W w e) (O : Orbit P e) (n i : ℕ) :=
  let a := (P.L:ℝ)^n
  scl ((a^scalingDimension e)^2) a (reflected (H.volumeData O) i)

def physicalShift (H : Ready W w e) (O : Orbit P e) (n i : ℕ) (f : Test) :=
  let a := (P.L:ℝ)^n
  scl (a^scalingDimension e) a (insertionShift H O n i f)

lemma physical_eval (H : Ready W w e) (O : Orbit P e) (n i : ℕ) (x : E3) :
    (physicalKernel H O n i : E3 → ℝ) x =
      (((P.L:ℝ)^n)^scalingDimension e)^2 * Aux.bands O.S.D P.L i (((P.L:ℝ)^n) • x) :=
  congrArg (_ * ·) (bands_symm O i _)

lemma physical_support (H : Ready W w e) (O : Orbit P e) (n m : ℕ) {x : E3}
    (hx : (P.L:ℝ)^m ≤ ‖x‖) :
    (physicalKernel H O n (n+m) : E3 → ℝ) x = 0 := by
  rw [physical_eval,bands_zero O _ _ ?_,mul_zero]
  rw [pow_add,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left hx (by positivity)

lemma physical_cs (H : Ready W w e) (O : Orbit P e) (n m : ℕ) :
    Cs (physicalKernel H O n (n+m)) :=
  HasCompactSupport.intro (isCompact_closedBall 0 ((P.L:ℝ)^m))
    fun _ hx => physical_support H O n m (lt_of_not_ge fun he => hx (mem_closedBall_zero_iff.mpr he)).le

lemma push_test (P : Plan N) (e : ℝ) (n : ℕ) (f : Test) (F : E3 → ℝ) :
    (∫ y, fU (scalingDimension e) ((P.L:ℝ)^n)⁻¹ f y * F y) =
      ((P.L:ℝ)^n)^scalingDimension e *
        ∫ y, (raw f : E3 → ℝ) y * F (((P.L:ℝ)^n) • y) := by
  have hl := pow_pos (zero_lt_one.trans P.L1) n
  have ht := Volume.push_source (inv_pos.mpr hl) (scalingDimension e) (raw f) F
  rw [Real.inv_rpow hl.le,Real.rpow_neg hl.le,inv_inv,inv_inv] at ht
  simp only [Volume.nextSource,raw,Function.comp_apply,map_smul] at ht
  exact ht

theorem shift_formula (H : Ready W w e) (O : Orbit P e) (n m : ℕ)
    (hf : HasCompactSupport f) : physicalShift H O n (n+m) f =
      cvl (physicalKernel H O n (n+m)) (raw f) := by
  ext x
  rw [physicalShift,scl_apply,insertionShift,offset_eval _ _ (source_compact P e n hf),
    source_eq,cvl_apply' (physical_cs H O n m)]
  let a := (P.L:ℝ)^n
  erw [push_test P e n f (fun y => Aux.bands O.S.D P.L (n+m) (y-a • x))]
  rw [← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [physical_eval,smul_sub,← bands_symm O (n+m) (((P.L:ℝ)^n) • y-((P.L:ℝ)^n) • x),neg_sub]
  ring

theorem variance_formula (H : Ready W w e) (O : Orbit P e) (n i : ℕ) (f : Test) :
    varianceAt H O n i f =
      ∫ x, (raw f : E3 → ℝ) x * (physicalShift H O n i f : E3 → ℝ) x := by
  unfold varianceAt observe ell
  simp_rw [mul_comm _ (fU _ _ _ _)]
  rw [push_test,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [physicalShift,scl_apply,mul_left_comm]

def comparisonKernel (D : DCutoff) (O : Orbit P e) (n m : ℕ) : Sm :=
  slice D (Δ := scalingDimension e) (by rw [← O.S.M.delta]; linarith [O.S.delta_bounds.1])
    (inv_pos.mpr (pow_pos (zero_lt_one.trans P.L1) m)) ((inv_le_one_of_one_le₀
      (one_le_pow₀ P.L1.le)).trans (one_le_pow₀ P.L1.le (n := n)))

lemma comparison_cs (D : DCutoff) (O : Orbit P e) (n m : ℕ) : Cs (comparisonKernel D O n m) :=
  by unfold comparisonKernel; exact slice_compact _ _ _ _

lemma comparison_eval (D : DCutoff) (O : Orbit P e) (n m : ℕ) (x : E3) :
    (comparisonKernel D O n m : E3 → ℝ) x =
      (((P.L:ℝ)^n)^scalingDimension e)^2 *
        refBand D P.L (scalingDimension e) (n+m) (((P.L:ℝ)^n) • x) := by
  rw [comparisonKernel,slice_eq,refBand,map_smul,D.rescale_P _ P.odd.pos]

lemma physical_gap (H : Ready W w e) (O : Orbit P e) (D : DCutoff) (n m : ℕ) :
    (∫ x, |(physicalKernel H O n (n+m) : E3 → ℝ) x - (comparisonKernel D O n m : E3 → ℝ) x|) =
      ((P.L:ℝ)^n)^(2*scalingDimension e-3) * ∫ x, |diffBand O D (n+m) x| := by
  have hp := pow_pos (zero_lt_one.trans P.L1) n
  simp_rw [physical_eval,comparison_eval,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg (((P.L:ℝ)^n)^scalingDimension e))]
  erw [integral_const_mul,Measure.integral_comp_smul volume (fun x => |diffBand O D (n+m) x|)
    ((P.L:ℝ)^n),show Module.finrank ℝ E3 = 3 by simp,abs_of_pos (by positivity),smul_eq_mul,
    ← mul_assoc,← Real.rpow_mul_natCast hp.le,Real.rpow_sub hp,Real.rpow_ofNat]
  push_cast
  rw [div_eq_mul_inv,mul_comm (scalingDimension e)]

end
end ConformalPhi4.Flow.FC.UV.Marked
