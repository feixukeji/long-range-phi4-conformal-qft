import ConformalPhi4.WardMassMark

/-! The mass and quartic axes are cell averages up to a quadratic error.
For the remainder coordinate the mixed norm suffices without a loss. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal ComplexConjugate SchwartzMap
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics.Frame
noncomputable section
open BMS Tiling Classical FSp BMS.Reality BMS.Projection EndPoint BMS.Wick Volume
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {X : Finset Blk} {U : PairPlan P}
  (F : Dynamics.Frame A g m C B)

open Dichotomy

lemma pure_differential (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (x : A.Tangent) :
    BMS.Unit.pureWeight (dotCell A g m n x) {Δ₀} =
      -((A.S.rg.b*x.1) • cellData A g m n .square +
        (A.S.rg.a*x.2.1) • cellData A g m n .fourth) := by
  funext Y φ
  by_cases h : Y = {Δ₀}
  swap
  · simp [BMS.Unit.pureWeight,h,cellData_off A g m n _ h]
  subst Y
  rw [BMS.Unit.pureWeight,if_pos rfl,prod_singleton,BMS.Unit.cell,dif_pos (mem_singleton_self _)]
  change dotCell A g m n x Δ₀ φ = _
  have h₁ : potential Set.univ 1 0 (variance₀ A) φ =
      meanPoly (Wick.anchor Δ₀) .fourth (variance₀ A) φ := by
    rw [potential,sum_eq_single_of_mem (Wick.anchor Δ₀) (mem_univ _)]
    · simp only [Set.univ_inter,one_mul,zero_mul,add_zero]; rfl
    exact fun y _ h => False.elim (h (Subtype.ext (mem_singleton.mp y.property)))
  have h₂ : potential Set.univ 0 1 (variance₀ A) φ =
      meanPoly (Wick.anchor Δ₀) .square (variance₀ A) φ := by
    rw [potential,sum_eq_single_of_mem (Wick.anchor Δ₀) (mem_univ _)]
    · simp only [Set.univ_inter,one_mul,zero_mul,zero_add]; rfl
    exact fun y _ h => False.elim (h (Subtype.ext (mem_singleton.mp y.property)))
  rw [dotCell,cellChange,potential_decompose,h₁,h₂]
  simp only [Pi.neg_apply,Pi.add_apply,Pi.smul_apply,cellData_at,Complex.real_smul,
    cellFactor,potentialAt,dotG,dotM,variance₀]
  ring

def markMap (n : ℕ) : A.Tangent →ₗ[ℝ] A.RealV :=
  F.critical.blockMark F.small F.units rfl n

def markError (n : ℕ) : A.Tangent →ₗ[ℝ] A.RealV :=
  F.markMap n +
    (A.S.rg.b • LinearMap.fst ℝ ℝ A.Stable).smulRight (F.cellVector n .square) +
    (A.S.rg.a • ((LinearMap.fst ℝ ℝ A.S.rg.Rem).comp
      (LinearMap.snd ℝ ℝ A.Stable))).smulRight (F.cellVector n .fourth)

lemma error_data (n : ℕ) (x : A.Tangent) :
    (F.markError n x).val.val =
      blockData A g m n Δ₀ x - BMS.Unit.pureWeight (dotCell A g m n x) {Δ₀} := by
  change ((F.markMap n x + (A.S.rg.b*x.1) • F.cellVector n .square +
    (A.S.rg.a*x.2.1) • F.cellVector n .fourth).val.val : Data A) = _
  rw [pure_differential,sub_neg_eq_add,add_assoc]
  have h : (F.markMap n x).val.val = blockData A g m n Δ₀ x :=
    (F.critical.blockMark_eq F.small F.units rfl n x).1
  simp only [Submodule.coe_add,Submodule.coe_smul_of_tower,F.cell_eq,h]

def errorCap (P : Plan N) := (baseError P + baseError P + shareCap P)

lemma errorCap_pos (P : Plan N) : 0 < errorCap P := by
  have := baseError_pos P
  have := shareCap_pos P
  unfold errorCap; positivity

lemma error_small (n : ℕ) {x : A.Tangent} (hx : ‖x‖ ≤ 1/10) :
    A.combined (F.markError n x).val ≤ errorCap P * ε^2 := by
  obtain ⟨k,hk⟩ := F.critical.represents n
  have hk' : values (A := A) k = A.bulkInput g m n := hk
  have h₁ := F.correction_budget hk' (F.critical.dotCell_good F.small hx n rfl)
  have h₂ := F.correction_budget hk' (good_empty A Δ₀)
  have h₃ := (h₁.sub h₂).plus (F.share_budget hx n)
  have hp : BMS.Unit.pureWeight (hσ := A.S.rg.hσ) (fun _ _ => 0) {Δ₀} = 0 := by
    funext Y φ
    by_cases hy : Δ₀ ∈ Y
    · simp [BMS.Unit.pureWeight,BMS.Unit.cell,hy]
    have h : Y ≠ {Δ₀} := fun e => hy (e.symm ▸ mem_singleton_self _)
    simp [BMS.Unit.pureWeight,h]
  have hb := errorCap_pos P
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ errorCap P*ε^2)).mp
  rw [combined_eq,error_data,blockData,cellInsertion_eq hk',BMS.Unit.mark,
    BMS.Unit.mark,hp,zero_add,add_sub_right_comm,sub_right_comm,add_sub_cancel_left,
    errorCap,add_mul,add_mul]
  exact h₃.mixed_le

lemma error_le (n : ℕ) (x : A.Tangent) :
    A.combined (F.markError n x).val ≤ (10*errorCap P*ε^2) * ‖x‖ := by
  by_cases h : x = 0
  · subst x; erw [map_zero,norm_zero,mul_zero]; exact (combined_zero A Δ₀).le
  have hn := norm_pos_iff.mpr h
  let r := 10*‖x‖
  have hr : 0 < r := by unfold r; positivity
  have ht : ‖r⁻¹ • x‖ ≤ 1/10 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    unfold r; field_simp; exact le_rfl
  have he := F.error_small n ht
  erw [map_smul,Submodule.coe_smul_of_tower,combined_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hr.le),inv_mul_le_iff₀ hr] at he
  exact he.trans_eq (by unfold r; ring)

lemma rem_bound (n : ℕ) (v : A.S.rg.Rem) :
    A.combined (F.markMap n (0,0,v)).val ≤ A.S.rg.r * ‖v‖ := by
  let x : A.Tangent := (0,0,v)
  have h : (F.markMap n x).val.val = share A Δ₀ (dotR A x).val := by
    rw [markMap,(F.critical.blockMark_eq F.small F.units rfl n x).1]
    funext Y φ
    simp only [blockData,Pi.add_apply,cellInsertion,share,dotK,dotCell,dotQ,qChange,
      cellChange,dotG,dotM,x,mul_zero,Complex.ofReal_zero,potential,zero_mul,add_zero,
      integral_zero,sum_const_zero,neg_zero,zero_add]
    split_ifs <;> exact zero_add _
  have hv : A.S.rg.r * ‖v‖ = ‖dotR A x‖ := by
    unfold dotR; erw [norm_smul,Real.norm_of_nonneg A.S.rg.rp.le]
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg A.S.rg.rp.le (norm_nonneg v))).mp
  rw [combined_eq,h,hv,A.S.rg.norm_rem]
  exact max_le ((share_star (dotR_regular A x) _).trans (le_max_right _ _))
    ((mul_le_mul_of_nonneg_left (share_large (dotR_regular A x) _) zero_le).trans (le_max_left _ _))

def nonmassPrice (P : Plan N) := 10 * errorCap P + readPrice P .fourth + 1

lemma nonmassPrice_big (P : Plan N) : 1 ≤ nonmassPrice P := by
  exact le_add_of_nonneg_left (add_nonneg (mul_nonneg (by norm_num) (errorCap_pos P).le)
    (readPrice_pos P .fourth).le)

lemma quartic_bound (n : ℕ) (t : ℝ) :
    A.combined (F.markMap n (0,t,0)).val ≤ nonmassPrice P * (A.S.rg.a * |t|) := by
  let x : A.Tangent := (0,t,0)
  have he : F.markMap n x = F.markError n x - (A.S.rg.a*t) • F.cellVector n .fourth := by
    change _ = F.markMap n x + (A.S.rg.b*0) • F.cellVector n .square +
      (A.S.rg.a*t) • F.cellVector n .fourth - _
    rw [mul_zero,zero_smul,add_zero]
    exact (add_sub_cancel_right (F.markMap n x) ((A.S.rg.a*t) • F.cellVector n .fourth)).symm
  have hn : ‖x‖ = |t| := by
    unfold x; erw [Prod.norm_def,Prod.norm_def,norm_zero,norm_zero,Real.norm_eq_abs,
      max_eq_left (abs_nonneg t),max_eq_right (abs_nonneg t)]
  have ha := A.S.rg.ap
  have ht : ε^2 ≤ A.S.rg.a := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge A.S.small.range.1
      (A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)) (by norm_num)
  have hp := errorCap_pos P
  rw [he,Submodule.coe_sub,Submodule.coe_smul_of_tower]
  refine (combined_sub _ _).trans ?_
  rw [combined_smul,Real.norm_eq_abs,abs_mul,abs_of_pos ha]
  refine (add_le_add (F.error_le n x) (mul_le_mul_of_nonneg_left (F.cell_bound n .fourth)
    (by positivity))).trans ?_
  rw [hn,mul_assoc,mul_comm (A.S.rg.a*|t|),nonmassPrice,add_mul,add_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht (abs_nonneg _))
    (by positivity)) le_rfl).trans (le_add_of_nonneg_right (by positivity))

theorem nonmass_bound (n : ℕ) (x : A.Tangent) :
    A.combined (F.markMap n (x-x.1 • e A.Stable)).val ≤ nonmassPrice P * A.S.rg.nonmass x := by
  have he : x-x.1 • e A.Stable = ((0,x.2.1,0) : A.Tangent) + (0,0,x.2.2) := by
    apply Prod.ext
    · change x.1 - x.1*1 = (0:ℝ)+0; ring
    change x.2 - x.1 • (0 : A.Stable) = _
    erw [smul_zero,sub_zero]
    exact Prod.ext (add_zero _).symm (zero_add _).symm
  rw [he,map_add,Submodule.coe_add,RG.nonmass,mul_add]
  exact (combined_add _ _).trans (add_le_add (F.quartic_bound _ _) ((F.rem_bound _ _).trans
    (le_mul_of_one_le_left (mul_nonneg A.S.rg.rp.le (norm_nonneg _)) (nonmassPrice_big P))))

lemma mass_error (n : ℕ) :
    A.combined (F.markMap n (e A.Stable) + A.S.rg.b • F.cellVector n .square).val ≤
      10*errorCap P*ε^2 := by
  have h := F.error_le n (e A.Stable)
  have hn : ‖e A.Stable‖ = 1 := by simp [e,Prod.norm_def]
  rw [hn,mul_one] at h
  change A.combined (F.markMap n (e A.Stable) + (A.S.rg.b*1) • F.cellVector n .square +
    (A.S.rg.a*0) • F.cellVector n .fourth).val ≤ _ at h
  rwa [mul_one,mul_zero,zero_smul,add_zero] at h

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics.Frame
