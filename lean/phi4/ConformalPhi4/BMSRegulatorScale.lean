import ConformalPhi4.BMSEstimates

/-! B1 的粗块重标度，包含由细块占据的子区域。 -/

open Set Finset MeasureTheory Filter Classical
open scoped Pointwise InnerProductSpace

namespace ConformalPhi4.BMS

open Flow Flow.FC Tiling

private theorem block_norm_sq (x : Blk) (u : BlockL2 x) :
    ‖u‖ ^ 2 = ∫ y in cb x, u y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private theorem shrink_norm_sq {L : ℕ} (hL : Odd L) (x : Blk) (u : BlockL2 (up (L := L) x)) :
    ‖shrinkL2 hL x u‖ ^ 2 =
      (L : ℝ) ^ 3 * ∫ y in (L : ℝ)⁻¹ • cb x, u y ^ 2 := by
  have hpos : (0 : ℝ) < L := by exact_mod_cast hL.pos
  rw [block_norm_sq]
  calc
    _ = ∫ y in cb x, u ((L : ℝ)⁻¹ • y) ^ 2 :=
      integral_congr_ae ((shrinkL2_ae hL x u).mono fun y hy => congrArg (· ^ 2) hy)
    _ = _ := by
      rw [Measure.setIntegral_comp_smul_of_pos (volume : Measure E3) (fun y => u y ^ 2) _ (inv_pos.2 hpos)]
      simp [Module.finrank_fintype_fun_eq_card]

/-- 细块占据的子区域在粗坐标中的像。 -/
def scaledRegion (L : ℕ) (X : Finset Blk) : Set E3 := ⋃ x ∈ X, (L : ℝ)⁻¹ • cb x

private theorem scaled_fiber {L : ℕ} (hL : Odd L) {X Z : Finset Blk} {i : ℕ}
    (hXZ : ∀ x ∈ X, up (L := L) x ∈ Z) (hZ : ∀ z ∈ Z, z.lev = i)
    (z : Z) :
    (⋃ x ∈ (Finset.univ : Finset X).filter
      (fun x => (⟨up (L := L) x.val, hXZ x.val x.property⟩ : Z) = z),
        (L : ℝ)⁻¹ • cb x.val) = scaledRegion L X ∩ cb z.val := by
  classical
  ext y
  simp only [scaledRegion, mem_iUnion, exists_prop, Set.mem_inter_iff, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, h, hx⟩
    exact ⟨⟨x.val, x.property, hx⟩, (congrArg Subtype.val h) ▸ shrink_cb hL x.val hx⟩
  · rintro ⟨⟨x, hx, hy⟩, hz⟩
    have hp : up (L := L) x = z.val := by
      by_contra hne
      exact Set.disjoint_left.1 (FSp.cb_disj hZ (hXZ x hx) z.property hne)
        (shrink_cb hL x hy) hz
    exact ⟨⟨x, hx⟩, Subtype.ext hp, hy⟩

private theorem scaled_integrals {L : ℕ} (hL : Odd L) {X Z : Finset Blk} {i j : ℕ}
    (hXZ : ∀ x ∈ X, up (L := L) x ∈ Z) (hX : ∀ x ∈ X, x.lev = j)
    (hZ : ∀ z ∈ Z, z.lev = i)
    {σ : ℕ} {hσ : 2 ≤ σ} (φ : Field σ hσ Z) (a : {a // a ∈ mi σ}) :
    (∑ x : X, ∫ y in (L : ℝ)⁻¹ • cb x.val,
      ((φ.val.ofLp ⟨up (L := L) x.val, hXZ x.val x.property⟩).ofLp a y) ^ 2) =
    ∑ z : Z, ∫ y in scaledRegion L X ∩ cb z.val, ((φ.val.ofLp z).ofLp a y) ^ 2 := by
  classical
  let u : X → Z := fun x => ⟨up (L := L) x.val, hXZ x.val x.property⟩
  rw [← Finset.sum_fiberwise (Finset.univ : Finset X) u]
  refine sum_congr rfl fun z _ => ?_
  let S := (Finset.univ : Finset X).filter fun x => u x = z
  have hF (x : X) (hx : x ∈ S) :
      (∫ y in (L : ℝ)⁻¹ • cb x.val, ((φ.val.ofLp (u x)).ofLp a y) ^ 2) =
        ∫ y in (L : ℝ)⁻¹ • cb x.val, ((φ.val.ofLp z).ofLp a y) ^ 2 := by
    rw [(mem_filter.1 hx).2]
  rw [sum_congr rfl hF, ← scaled_fiber hL hXZ hZ z]
  symm
  have hpos : (0 : ℝ) < L := by exact_mod_cast hL.pos
  let e := (Homeomorph.smulOfNeZero ((L : ℝ)⁻¹) (inv_ne_zero hpos.ne') : E3 ≃ₜ E3).toMeasurableEquiv
  apply integral_biUnion_finset
  · intro x _
    exact e.measurableSet_image.2 (cb_meas x.val)
  · intro x hx x' hx' hne
    have hdis := FSp.cb_disj hX x.property x'.property (fun h => hne (Subtype.ext h))
    exact hdis.image (e.injective.injOn (s := Set.univ)) (Set.subset_univ _) (Set.subset_univ _)
  · intro x hx
    have hxup : up (L := L) x.val = z.val := congrArg Subtype.val (mem_filter.1 hx).2
    have hi : IntegrableOn (fun y => ((φ.val.ofLp z).ofLp a y) ^ 2) (cb z.val) :=
      (Lp.memLp ((φ.val.ofLp z).ofLp a)).integrable_sq
    exact hi.mono_set (hxup ▸ shrink_cb hL x.val)

private theorem order_pos_of_ne_zero {a : MultiIndex} (ha : a ≠ 0) : 0 < order a := by
  by_contra! h
  apply ha
  funext ν
  simp only [Pi.zero_apply]
  unfold order at h
  have h0 : a 0 = 0 := by omega
  have h1 : a 1 = 0 := by omega
  have h2 : a 2 = 0 := by omega
  fin_cases ν
  · exact h0
  · exact h1
  · exact h2

/-- B1 重标度的能量界。目标积分只取细块在粗坐标中覆盖的区域。 -/
theorem gradientEnergy_shrink {L : ℕ} (hL : Odd L) {X Z : Finset Blk} {i j σ : ℕ}
    (hσ : 2 ≤ σ) (hXZ : ∀ x ∈ X, up (L := L) x ∈ Z) (hX : ∀ x ∈ X, x.lev = j)
    (hZ : ∀ z ∈ Z, z.lev = i) (d : ℝ) (φ : Field σ hσ Z) :
    gradientEnergy (shrinkField hL d hXZ φ) ≤ (L : ℝ) ^ (1 - 2 * d) *
      ∑ z : Z, ∑ a : {a // a ∈ mi σ}, if a.val = 0 then 0 else
        ∫ y in scaledRegion L X ∩ cb z.val, ((φ.val.ofLp z).ofLp a y) ^ 2 := by
  classical
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast (Nat.succ_le_of_lt hL.pos)
  have hpos : (0 : ℝ) < L := zero_lt_one.trans_le hL'
  unfold gradientEnergy
  rw [sum_comm]
  calc
    _ ≤ (L : ℝ) ^ (1 - 2 * d) * ∑ a : {a // a ∈ mi σ},
      if a.val = 0 then 0 else
        ∑ x : X, ∫ y in (L : ℝ)⁻¹ • cb x.val,
          ((φ.val.ofLp ⟨up (L := L) x.val, hXZ x.val x.property⟩).ofLp a y) ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun a _ => ?_
      by_cases ha : a.val = 0
      · simp [ha]
      simp only [if_neg ha, mul_sum]
      refine sum_le_sum fun x _ => ?_
      let u := (φ.val.ofLp ⟨up (L := L) x.val, hXZ x.val x.property⟩).ofLp a
      change ‖(L : ℝ) ^ (-d - order a.val) • shrinkL2 hL x.val u‖ ^ 2 ≤
        (L : ℝ) ^ (1 - 2 * d) * ∫ y in (L : ℝ)⁻¹ • cb x.val, u y ^ 2
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hpos _),
        mul_pow, shrink_norm_sq, ← mul_assoc, ← Real.rpow_natCast,
        ← Real.rpow_mul hpos.le, ← Real.rpow_natCast, ← Real.rpow_add hpos]
      have ho := order_pos_of_ne_zero ha
      apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ => sq_nonneg _)
      apply Real.rpow_le_rpow_of_exponent_le hL'
      push_cast
      have : (1 : ℝ) ≤ order a.val := by exact_mod_cast (Nat.succ_le_of_lt ho)
      linarith
    _ = _ := by
      congr 1
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      by_cases ha : a.val = 0
      · simp [ha]
      simpa only [if_neg ha] using scaled_integrals hL hXZ hX hZ φ a

/-- B1 的确定性粗块重标度。标量条件可由 L 充分大取得。 -/
theorem regulator_shrink {L : ℕ} (hL : Odd L) {X Z : Finset Blk} {i j σ : ℕ}
    (hσ : 2 ≤ σ) (hXZ : ∀ x ∈ X, up (L := L) x ∈ Z) (hX : ∀ x ∈ X, x.lev = j)
    (hZ : ∀ z ∈ Z, z.lev = i) (d κ : ℝ) (hκ : 0 ≤ κ)
    (hscale : 3 * (L : ℝ) ^ (1 - 2 * d) ≤ 1) (φ : Field σ hσ Z) :
    largeReg (3 * κ) (shrinkField hL d hXZ φ) ≤ regulatorOn κ (scaledRegion L X) φ := by
  rw [largeReg, regulatorOn]
  apply Real.exp_le_exp.2
  refine (mul_le_mul_of_nonneg_left (gradientEnergy_shrink hL hσ hXZ hX hZ d φ) (by positivity)).trans ?_
  have h : 0 ≤ ∑ z : Z, ∑ a : {a // a ∈ mi σ}, if a.val = 0 then 0 else
        ∫ y in scaledRegion L X ∩ cb z.val, ((φ.val.ofLp z).ofLp a y) ^ 2 := by
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs
      · exact le_rfl
      · exact integral_nonneg fun _ => sq_nonneg _
  have hk : 3 * κ * (L : ℝ) ^ (1 - 2 * d) ≤ κ := by
    nlinarith [mul_nonneg hκ (sub_nonneg.mpr hscale)]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hk h

/-- B1 的物理场维数使重标度系数至多为一。 -/
theorem regulator_shrink_b0 {L : ℕ} (hL : Odd L) (hlarge : 32 ≤ L)
    {ε : ℝ} (hε : ε ≤ 1 / 5) {X Z : Finset Blk} {i j σ : ℕ}
    (hσ : 2 ≤ σ) (hXZ : ∀ x ∈ X, up (L := L) x ∈ Z) (hX : ∀ x ∈ X, x.lev = j)
    (hZ : ∀ z ∈ Z, z.lev = i) (κ : ℝ) (hκ : 0 ≤ κ) (φ : Field σ hσ Z) :
    largeReg (3 * κ) (shrinkField hL (scalingDimension ε) hXZ φ) ≤
      regulatorOn κ (scaledRegion L X) φ := by
  have hL' : (32 : ℝ) ≤ L := by exact_mod_cast hlarge
  have he : (L : ℝ) ^ (1 - 2 * scalingDimension ε) ≤ (1 / 4 : ℝ) := by
    calc
      _ ≤ (L : ℝ) ^ (-(2 / 5) : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le (by linarith)
        unfold scalingDimension
        linarith
      _ ≤ (32 : ℝ) ^ (-(2 / 5) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hL' (by norm_num)
      _ = _ := by
        rw [show (32 : ℝ) = 2 ^ (5 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num [Real.rpow_neg, Real.rpow_two]
  exact regulator_shrink hL hσ hXZ hX hZ _ κ hκ (by linarith) φ

end ConformalPhi4.BMS
