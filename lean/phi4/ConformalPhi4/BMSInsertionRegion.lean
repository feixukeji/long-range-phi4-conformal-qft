import ConformalPhi4.BMSOrbitStability

/-! 删去至多八个细块后的粗坐标区域及其体积。 -/
open MeasureTheory Finset
open scoped Pointwise ENNReal
namespace ConformalPhi4.BMS
open Flow Flow.FC Tiling Classical
noncomputable section

variable {L i : ℕ} {X W Z : Finset Blk}

theorem scaled_meas (hL : 0 < L) (X : Finset Blk) : MeasurableSet (scaledRegion L X) := by
  have h : 0 < (L:ℝ) := by exact_mod_cast hL
  let e := (Homeomorph.smulOfNeZero ((L:ℝ)⁻¹) (inv_ne_zero h.ne') : E3 ≃ₜ E3).toMeasurableEquiv
  exact X.measurableSet_biUnion fun x _ => e.measurableSet_image.2 (cb_meas x)

theorem scaled_disj (hL : 0 < L) (hx : ∀ x ∈ X, x.lev = i) :
    (X : Set Blk).PairwiseDisjoint (fun x => (L:ℝ)⁻¹ • cb x) := by
  have h : 0 < (L:ℝ) := by exact_mod_cast hL
  let e := (Homeomorph.smulOfNeZero ((L:ℝ)⁻¹) (inv_ne_zero h.ne') : E3 ≃ₜ E3).toMeasurableEquiv
  exact fun _ ha _ hb hne => (FSp.cb_disj hx ha hb hne).image (e.injective.injOn (s := Set.univ))
    (Set.subset_univ _) (Set.subset_univ _)

theorem kids_level (hL : Odd L) (hz : ∀ z ∈ Z, z.lev = i+1) :
    ∀ x ∈ kids L Z, x.lev = i := by
  intro x hx
  have h := hz _ ((mem_kids hL hz).mp hx)
  exact Nat.succ.inj h

theorem scaled_kids (hL : Odd L) (hz : ∀ z ∈ Z, z.lev = i+1) :
    scaledRegion L (kids L Z) = blockRegion Z := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast hL.pos
  ext y
  simp only [scaledRegion, blockRegion, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨x,hx,hy⟩
    exact ⟨_, (mem_kids hL hz).mp hx, shrink_cb hL x hy⟩
  · rintro ⟨z,hz',hy⟩
    have hm : (L:ℝ) • y ∈ (L:ℝ) • cb z := ⟨y,hy,rfl⟩
    rw [FSp.smul_cb hL (hz _ hz')] at hm
    obtain ⟨x,hx,hs⟩ := Set.mem_iUnion₂.mp hm
    exact ⟨x,(mem_kids hL hz).mpr (by
      have h := (mem_kids hL (i := i) (A := {z}) (by simpa using hz _ hz')).mp hx
      rwa [mem_singleton.mp h]),_,hs,inv_smul_smul₀ hp.ne' _⟩

theorem scaled_erase (hL : Odd L) (hz : ∀ z ∈ Z, z.lev = i+1) (hw : W ⊆ kids L Z) :
    scaledRegion L (kids L Z \ W) = blockRegion Z \ scaledRegion L W := by
  rw [← scaled_kids hL hz]
  ext y
  simp only [scaledRegion, Set.mem_sdiff, Set.mem_iUnion, exists_prop, mem_sdiff]
  constructor
  · rintro ⟨x,⟨hx,hn⟩,hy⟩
    refine ⟨⟨x,hx,hy⟩,?_⟩
    rintro ⟨z,hz',hy'⟩
    exact Set.disjoint_left.mp (scaled_disj hL.pos (kids_level hL hz) hx (hw hz')
      (fun h => hn (h.symm ▸ hz'))) hy hy'
  · rintro ⟨⟨x,hx,hy⟩,hn⟩
    exact ⟨x,⟨hx,fun h => hn ⟨x,h,hy⟩⟩,hy⟩

theorem scaled_volume_le (hL : 4 ≤ L) (hw : W.card ≤ 8) :
    (volume : Measure E3) (scaledRegion L W) ≤ 1/2 := by
  have hl : (4:ℝ) ≤ L := by exact_mod_cast hL
  have hp : 0 < (L:ℝ) := by linarith
  refine (measure_biUnion_finset_le W (fun x => (L:ℝ)⁻¹ • cb x)).trans ?_
  have he (x : Blk) : (volume : Measure E3) ((L:ℝ)⁻¹ • cb x) ≤ ENNReal.ofReal (1/16) := by
    rw [Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr hp.le),cb_vol,mul_one,
      Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
    apply ENNReal.ofReal_le_ofReal
    exact (pow_le_pow_left₀ (inv_nonneg.mpr hp.le) (inv_anti₀ (by norm_num) hl) 3).trans (by norm_num)
  refine (sum_le_sum (fun x _ => he x)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hn : (W.card:ℝ≥0∞) ≤ 8 := by exact_mod_cast hw
  refine (mul_le_mul_of_nonneg_right hn zero_le).trans ?_
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num [ENNReal.ofReal_div_of_pos]

theorem scaled_volume_ge (hL : 4 ≤ L) (hz : Z.Nonempty) (hw : W.card ≤ 8) :
    (1/2 : ℝ≥0∞) ≤ volume (blockRegion Z \ scaledRegion L W) := by
  obtain ⟨x,hx⟩ := hz
  have hm : (1:ℝ≥0∞) ≤ volume (blockRegion Z) := by
    rw [← cb_vol x]
    exact measure_mono (Set.subset_iUnion_of_subset x (Set.subset_iUnion_of_subset hx (Set.Subset.refl _)))
  have hu := scaled_volume_le hL hw
  have ht : (1:ℝ≥0∞)/2 + 1/2 = 1 := ENNReal.add_halves _
  have hfin : volume (scaledRegion L W) ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) hu
  apply (ENNReal.le_of_add_le_add_right hfin)
  refine (add_le_add le_rfl hu).trans ?_
  rw [ht]
  refine hm.trans (le_trans (measure_mono ?_) (measure_union_le _ _))
  exact fun y hy => if h : y ∈ scaledRegion L W then Or.inr h else Or.inl ⟨hy,h⟩

theorem scaled_integral (hL : Odd L) (hz : ∀ z ∈ Z, z.lev = i+1)
    (hX : X ⊆ kids L Z) (f : E3 → ℝ) (hf : Continuous f) :
    ∑ x ∈ X, ∫ y in (L:ℝ)⁻¹ • cb x, f y =
      ∑ z ∈ Z, ∫ y in scaledRegion L X ∩ cb z, f y := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast hL.pos
  let a := (Homeomorph.smulOfNeZero ((L:ℝ)⁻¹) (inv_ne_zero hp.ne') : E3 ≃ₜ E3).toMeasurableEquiv
  have hs : scaledRegion L X ⊆ blockRegion Z := by
    rw [← scaled_kids hL hz]
    exact Set.iUnion₂_mono' fun x hx => ⟨x,hX hx,Set.Subset.refl _⟩
  have he : (⋃ z ∈ Z, scaledRegion L X ∩ cb z) = scaledRegion L X := by
    simp only [← Set.inter_iUnion]
    exact Set.inter_eq_left.mpr hs
  have hlev : ∀ x ∈ X, x.lev = i := fun x hx => kids_level hL hz _ (hX hx)
  refine Eq.trans (b := ∫ y in scaledRegion L X, f y) ?_ ?_
  · symm
    exact integral_biUnion_finset _ (fun x _ => a.measurableSet_image.2 (cb_meas x))
      (scaled_disj hL.pos hlev) (fun x _ => (ct_cb hf _).mono_set (shrink_cb hL x))
  · have h := integral_biUnion_finset (μ := volume) (f := f) Z
      (fun z _ => (scaled_meas hL.pos X).inter (cb_meas z))
      (fun _ hx _ hy hn => (FSp.cb_disj hz hx hy hn).mono Set.inter_subset_right Set.inter_subset_right)
      (fun z _ => (ct_cb hf z).mono_set Set.inter_subset_right)
    rwa [he] at h

end
end ConformalPhi4.BMS
