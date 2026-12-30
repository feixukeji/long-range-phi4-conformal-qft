import ConformalPhi4.Limit.CompactWard

/-! 裸插入可分布在固定有限块集内。B2(ii) 只需在达到最大迹的单块上使用。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ : ℝ} {A : D.Dynamics P ε} {X Y : Finset Blk} {σ : ℕ} {hσ : 2 ≤ σ}

lemma quarter_restrict (φ : BMS.Field σ hσ X) (hy : Y ⊆ X) :
    quarticOn (blockRegion Y) (restrictField hy φ) ≤ quarticOn (blockRegion X) φ := by
  let F := fun x : X => ∫ z in cb x.val, (fieldTrace φ x (zeroIndex 2) z)^4
  have he (S : Finset Blk) (x : S) : blockRegion S ∩ cb x.val = cb x.val :=
    Set.inter_eq_self_of_subset_right (Set.subset_iUnion_of_subset x.val
      (Set.subset_iUnion_of_subset x.property (Set.Subset.refl _)))
  let r := fun x : Y => (⟨x.val,hy x.property⟩ : X)
  have hi : Function.Injective r := fun _ _ h => Subtype.ext (congrArg (fun z : X => z.val) h)
  have hh : quarticOn (blockRegion Y) (restrictField hy φ) = ∑ x : Y, F (r x) := by
    refine sum_congr rfl fun x _ => ?_
    rw [he]
    exact setIntegral_congr_fun (cb_meas _) (fun z hz => congrArg (· ^ 4)
      (trace_restrictField hy φ x (zeroIndex 2) (cb_sub_cube hz)))
  rw [hh,← sum_image hi.injOn]
  simp only [quarticOn,he]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => integral_nonneg fun _ => by positivity)

lemma single_trace (hX : X.Nonempty) (φ : BMS.Field σ hσ X) :
    ∃ x : X, directionNorm σ hσ X φ ≤ directionNorm σ hσ {x.val}
      (restrictField (singleton_subset_iff.mpr x.property) φ) := by
  let I := X × {a // a ∈ mi 2}
  have h : (univ : Finset I).Nonempty :=
    ⟨(⟨_,hX.choose_spec⟩,zeroIndex 2),mem_univ _⟩
  obtain ⟨⟨x,a⟩,_,he⟩ := Seminorm.exists_apply_eq_finset_sup
    (fun p : I => (normSeminorm ℝ C(↥(cube p.1.val.pos), ℝ)).comp (traceL p.1 p.2)) h φ
  refine ⟨x,?_⟩
  rw [directionNorm,he]
  let ψ := restrictField (singleton_subset_iff.mpr x.property) φ
  change ‖traceL x a φ‖ ≤ _
  refine (ContinuousMap.norm_le _ (apply_nonneg _ _)).mpr fun z => ?_
  have hz := trace_le_direction ψ ⟨x.val,mem_singleton_self _⟩ a z.property
  unfold ψ at hz
  rw [trace_restrictField (singleton_subset_iff.mpr x.property) φ ⟨x.val,mem_singleton_self _⟩ a z.property] at hz
  exact hz

def pointCost (_A : D.Dynamics P ε) (j : ℕ) :=
  |P.G * (D.center P.L ε)^(-(j:ℝ)/4)|

lemma trace_power (A : D.Dynamics P ε) (hx : IsPoly P.L 0 X)
    (φ : BMS.Field A.S.rg.σ A.S.rg.hσ X) (j : ℕ) (hj : j ≤ 9) :
    directionNorm A.S.rg.σ A.S.rg.hσ X φ ^ j ≤
      pointCost A j * Real.exp (1/8 * D.center P.L ε * quarticOn (blockRegion X) φ) *
        largeReg P.κ φ := by
  obtain ⟨x,hx'⟩ := single_trace hx.1.1 φ
  have hi : IsPoly P.L 0 {x.val} := ⟨Step.conn_singleton _ _,fun y hy =>
    (mem_singleton.mp hy).symm ▸ hx.2 x.val x.property⟩
  have hvol : (1/2:ℝ≥0∞) ≤ volume (blockRegion {x.val} \ ∅) := by
    simp [blockRegion,cb_vol]
  have ht := singleton_subset_iff.mpr x.property
  let ψ := restrictField ht φ
  have hb := A.local_est.pointwiseField _ _ hi (by simp) ∅ MeasurableSet.empty
    (Set.empty_subset _) hvol ψ j hj
  rw [Set.sdiff_empty] at hb
  have hq : quarticOn (blockRegion {x.val}) ψ ≤ quarticOn (blockRegion X) φ := quarter_restrict _ _
  have hr : largeReg P.κ ψ ≤ largeReg P.κ φ := by
    rw [reg_restrict]
    refine le_trans (prod_le_prod_of_subset_of_one_le ht (fun _ _ =>
      zero_le_one.trans (regBlock_one P.κp.le φ _)) (fun _ _ _ => regBlock_one P.κp.le φ _)) ?_
    exact (reg_restrict P.κ φ (Subset.refl X)).symm.le
  have hd : 0 < D.center P.L ε := A.S.pos
  refine (pow_le_pow_left₀ (apply_nonneg _ _) hx' j).trans (hb.trans ?_)
  exact mul_le_mul (mul_le_mul (le_abs_self _) (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hq (by positivity))) (Real.exp_pos _).le (abs_nonneg _))
      hr (Real.exp_pos _).le (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)

end
end ConformalPhi4.Limit
