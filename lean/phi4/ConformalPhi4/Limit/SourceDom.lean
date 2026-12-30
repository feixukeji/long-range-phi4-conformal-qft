import ConformalPhi4.Limit.Uniform

/-! §3 带源有限积的支配。用 B1 在零外场时保留的质量项吸收 ζ(j)，
从而不需要任何额外的调节子参数。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Classical
open BMS.FluctuationLaw (smearSource)

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε : ℝ} {X Y : Finset Blk} {j : E3 → ℝ}

lemma support_region (hj : Ward1.BC j) (X : Finset Blk) (hx : Layer X) :
    ∃ Y, Layer Y ∧ X ⊆ Y ∧ ∀ z, j z ≠ 0 → z ∈ blockRegion Y := by
  obtain ⟨R,hR⟩ := hj.supp
  obtain ⟨r,hr⟩ := exists_nat_gt (R+1)
  refine ⟨X ∪ blocks r,fun x h => (mem_union.mp h).elim (hx x) (blocks_layer r x),
    subset_union_left,fun z hz => ?_⟩
  have he : ‖z‖ ≤ R := le_of_not_gt fun h => hz (hR z h)
  have h : Volume.block 0 (nearest (euclid z)) ∈ blocks r := by
    refine mem_blocks.mpr fun i => ?_
    have hv : |z i| ≤ R := (norm_le_pi_norm z i).trans he
    have hu : |z i - (nearest (euclid z) i : ℝ)| ≤ 1/2 := nearest_bound (euclid z) i
    have ht : |(nearest (euclid z) i : ℝ)| ≤ r := by
      rw [abs_le]
      have h₁ := abs_le.mp hu
      have h₂ := abs_le.mp hv
      constructor <;> linarith
    exact_mod_cast ht
  exact Set.mem_iUnion₂.mpr ⟨_,mem_union_right _ h,mem_boxAt.mp (show euclid z ∈
    boxAt (nearest (euclid z)) from rfl)⟩

lemma mass_absorb {α : ℝ} (ha : 0 < α) (hj : Ward1.BC j) (hy : Layer Y)
    (hs : ∀ z, j z ≠ 0 → z ∈ blockRegion Y) :
    ∃ B : ℝ, ∀ ζ : Sm, smearSource j ζ ≤ B + α * ∑ x ∈ Y, qI x LinearMap.id ζ := by
  obtain ⟨M,hM⟩ := hj.bd
  let b := M^2 / (4*α)
  refine ⟨Y.card * b,fun ζ => ?_⟩
  have hu := Ward1.int_bc hj (sm_cont ζ)
  rw [smearSource,← setIntegral_eq_integral_of_forall_compl_eq_zero (s := blockRegion Y)
    (fun z hz => mul_eq_zero_of_left (by_contra fun h => hz (hs z h)) _),blockRegion,
    integral_biUnion_finset Y (fun x _ => cb_meas x)
      (fun _ h _ k e => FSp.cb_disj hy h k e) (fun _ _ => hu.integrableOn),
    mul_sum,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have ht : IntegrableOn (fun _ => b) (cb x) := integrable_const _
  have hh := (sq_int x ζ).const_mul α
  refine (integral_mono hu.integrableOn (ht.add hh) (fun z => ?_)).trans_eq ?_
  · change j z * (ζ:E3 → ℝ) z ≤ b + α * (ζ:E3 → ℝ) z ^ 2
    unfold b
    have he := sq_le_sq.mpr ((hM z).trans (le_abs_self M))
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*α)
    rw [mul_add,mul_div_cancel₀ _ (by positivity)]
    nlinarith [sq_nonneg (j z-2*α*(ζ:E3 → ℝ) z)]
  · simp only [Pi.add_apply,integral_add ht hh,integral_const_mul,integral_const,
      probReal_univ,one_smul]
    rfl

def factor (A : D.Dynamics P ε) (j : E3 → ℝ) :=
  Source.factor A.J.M.P (smearSource j) 1

lemma factor_meas (A : D.Dynamics P ε) (hj : Ward1.BC j) : Measurable (factor A j) := by
  have h := FluctuationLaw.smearSource_measurable hj
  unfold factor Source.factor
  fun_prop

theorem source_dom (A : D.Dynamics P ε) (hj : Ward1.BC j) (hx : Layer X) :
    Integrable (fun ζ => |factor A j ζ| * largeReg (2*P.κ)
      (restrictSmooth A.S.rg.σ A.S.rg.hσ X ζ)) A.J.M.P := by
  obtain ⟨Y,hy,hxy,hj'⟩ := support_region hj X hx
  let α := fluctuationStrength P.L ε P.κ'
  have ha : 0 < α := mul_pos P.κ'p (Real.rpow_pos_of_pos (zero_lt_one.trans P.L1) _)
  obtain ⟨B,hB⟩ := mass_absorb ha hj hy hj'
  let v := ProbabilityTheory.variance (smearSource j) A.J.M.P / 2
  have hi := (A.local_est.regulator Y 0 hy 0).2.2.1
  have hg : Measurable (fun ζ => largeReg (2*P.κ)
      (restrictSmooth A.S.rg.σ A.S.rg.hσ X ζ)) := by
    simp only [largeReg_restrictSmooth]
    exact Finset.measurable_prod _ fun x _ => Real.measurable_exp.comp
      (measurable_const.mul (Finset.measurable_sum _ fun a _ => qI_meas x (pa_meas a)))
  refine (hi.const_mul (Real.exp (B-v))).mono'
    ((factor_meas A hj).abs.mul hg).aestronglyMeasurable (Eventually.of_forall fun ζ => ?_)
  have hk := P.κp
  let F := restrictSmooth A.S.rg.σ A.S.rg.hσ Y ζ
  have hreg : largeReg (2*P.κ) (restrictSmooth A.S.rg.σ A.S.rg.hσ X ζ) ≤ largeReg (2*P.κ) F := by
    unfold F
    rw [largeReg_restrictSmooth,largeReg_restrictSmooth]
    exact prod_le_prod_of_subset_of_one_le hxy (fun _ _ => (Real.exp_pos _).le)
      (fun x _ _ => Real.one_le_exp (mul_nonneg (by positivity)
        (sum_nonneg fun _ _ => qI_nonneg ..)))
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (show 0 ≤ largeReg (2*P.κ) (restrictSmooth A.S.rg.σ A.S.rg.hσ X ζ) from (Real.exp_pos _).le))]
  refine (mul_le_mul_of_nonneg_left hreg (abs_nonneg _)).trans ?_
  change |factor A j ζ| * largeReg (2*P.κ) F ≤ Real.exp (B-v) * jointReg P.κ α F 0
  have ht : smearSource j ζ ≤ B + α * massEnergy F := by
    unfold F
    rw [massEnergy_restrictSmooth]; exact hB ζ
  have hz : largeReg P.κ (0 : BMS.Field A.S.rg.σ A.S.rg.hσ Y) = 1 := by simp [largeReg,gradientEnergy]
  rw [factor,Source.factor,abs_of_pos (Real.exp_pos _),one_mul,one_pow,mul_one,
    jointReg,add_zero,hz,mul_one,fluctReg]
  simp only [largeReg,← Real.exp_add,Real.exp_le_exp]
  unfold v
  linarith

end
end ConformalPhi4.Limit
