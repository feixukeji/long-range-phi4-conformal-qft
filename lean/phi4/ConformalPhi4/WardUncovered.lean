import ConformalPhi4.WardTransfer

/-! Exact rescaling of the uncovered fine blocks, on the canonical Sobolev field. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 650000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {y : Blk} {X Y Z : Finset Blk} {p : ℝ}

def coarseDensity (L : ℕ) (e : ℝ) (g m : ℂ) (c : ℝ) (t : ℝ) : ℂ :=
  ((L:ℝ)^e : ℝ) * g * (wick4 c t : ℂ) +
  ((L:ℝ)^((3+e)/2) : ℝ) * m * (wick2 c t : ℂ)

lemma scaled_density (hl : 0 < L) (e : ℝ) (g m : ℂ) (c t : ℝ) :
    let d := scalingDimension e
    g * (wick4 ((L:ℝ)^(-(2*d))*c) ((L:ℝ)^(-d)*t) : ℂ) +
      m * (wick2 ((L:ℝ)^(-(2*d))*c) ((L:ℝ)^(-d)*t) : ℂ) =
      (((L:ℝ)^3)⁻¹ : ℝ) • coarseDensity L e g m c t := by
  intro d
  have hp : 0 < (L:ℝ) := by exact_mod_cast hl
  have hs : (L:ℝ)^(-(2*d)) = ((L:ℝ)^(-d))^2 := by
    rw [← Real.rpow_mul_natCast hp.le]
    congr 1; push_cast; ring
  have hq (n : ℕ) : (L:ℝ)^(3-(n:ℝ)*d) = (L:ℝ)^3 * ((L:ℝ)^(-d))^n := by
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_natCast (L:ℝ) 3, ← Real.rpow_add hp]
    congr 1; push_cast; ring
  have h₄ : (L:ℝ)^e = (L:ℝ)^3 * ((L:ℝ)^(-d))^4 := by
    rw [← hq]; congr 1; unfold d scalingDimension; push_cast; ring
  have h₂ : (L:ℝ)^((3+e)/2) = (L:ℝ)^3 * ((L:ℝ)^(-d))^2 := by
    rw [← hq]; congr 1; unfold d scalingDimension; push_cast; ring
  rw [hs,coarseDensity,h₄,h₂,Complex.real_smul]
  unfold wick4 wick2
  push_cast
  have hL : (L:ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  field_simp

/-- Reassemble an integral over the scaled union, allowing a separate integrand per block. -/
theorem sum_scaled_cells (ho : Odd L) (hx : ∀ x ∈ X, x.lev = 0)
    (hz : ∀ z ∈ Z, z.lev = 1) (hu : ∀ x ∈ X, up (L := L) x ∈ Z)
    (f : Z → E3 → ℂ) (hf : ∀ z, IntegrableOn (f z) (cb z.val)) :
    (∑ x : X, ∫ r in (L:ℝ)⁻¹ • cb x.val, f ⟨_,hu _ x.property⟩ r) =
      ∑ z : Z, ∫ r in scaledRegion L X ∩ cb z.val, f z r := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast ho.pos
  let a := (Homeomorph.smulOfNeZero ((L:ℝ)⁻¹) (inv_ne_zero hp.ne') : E3 ≃ₜ E3).toMeasurableEquiv
  have hsum (z : Z) : (∫ r in scaledRegion L X ∩ cb z.val, f z r) =
      ∑ x : X, ∫ r in ((L:ℝ)⁻¹ • cb x.val) ∩ cb z.val, f z r := by
    unfold scaledRegion
    rw [Set.iUnion₂_inter]
    rw [sum_coe_sort X (fun x => ∫ r in ((L:ℝ)⁻¹ • cb x) ∩ cb z.val, f z r)]
    exact integral_biUnion_finset _ (fun x _ => (a.measurableSet_image.2 (cb_meas x)).inter
      (cb_meas _)) (fun _ hu _ hv hn => (scaled_disj ho.pos hx hu hv hn).mono
        Set.inter_subset_left Set.inter_subset_left)
      (fun _ _ => (hf z).mono_set Set.inter_subset_right)
  simp_rw [hsum]
  rw [sum_comm (s := (univ : Finset Z))]
  apply sum_congr rfl
  intro x _
  let u : Z := ⟨_,hu _ x.property⟩
  rw [sum_eq_single_of_mem u (mem_univ _)]
  · have huL : (L:ℝ)⁻¹ • cb x.val ⊆ cb u.val := shrink_cb ho x.val
    rw [Set.inter_eq_left.mpr huL]
  · intro z _ hne
    have hd : Disjoint ((L:ℝ)⁻¹ • cb x.val) (cb z.val) :=
      (FSp.cb_disj hz u.property z.property (fun h => hne (Subtype.ext h.symm))).mono_left
        (shrink_cb ho x.val)
    rw [Set.disjoint_iff_inter_eq_empty.mp hd,setIntegral_empty]

lemma fine_potential_cell (ho : Odd L) (e : ℝ) (g m : ℂ) (c : ℝ)
    (hu : ∀ x ∈ Y, up (L := L) x ∈ Z) (φ : Field σ hσ Z) {l : Blk} (hl : l ∈ Y) :
    potential Set.univ g m ((L:ℝ)^(-(2*scalingDimension e))*c)
      (restrictField (singleton_subset_iff.mpr hl) (shrinkField ho (scalingDimension e) hu φ)) =
      ∫ r in (L:ℝ)⁻¹ • cb l, coarseDensity L e g m c (fieldTrace φ ⟨_,hu _ hl⟩ (zeroIndex 2) r) := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast ho.pos
  have hsingle : (univ : Finset (↥({l} : Finset Blk))) = {⟨l, mem_singleton_self l⟩} := by
    ext x
    simp [Subtype.ext_iff, mem_singleton.1 x.property]
  simp only [potential,hsingle,sum_singleton,Set.univ_inter]
  let f := fun r => coarseDensity L e g m c (fieldTrace φ ⟨_,hu _ hl⟩ (zeroIndex 2) r)
  refine Eq.trans (b := ∫ r in cb l, (((L:ℝ)^3)⁻¹ : ℝ) • f ((L:ℝ)⁻¹ • r)) ?_ ?_
  · apply setIntegral_congr_fun (cb_meas l)
    intro r hr
    have ht := trace_shrinkField ho hu (scalingDimension e) φ ⟨l,hl⟩ (zeroIndex 2) (cb_sub_cube hr)
    rw [show order (zeroIndex 2).val = 0 from rfl,Nat.cast_zero,sub_zero] at ht
    dsimp only
    have he := trace_restrictField (singleton_subset_iff.mpr hl) (shrinkField ho (scalingDimension e) hu φ)
      ⟨l,mem_singleton_self l⟩ (zeroIndex 2) (cb_sub_cube hr)
    rw [he]; erw [ht]
    exact scaled_density ho.pos e g m c _
  · rw [integral_smul,Measure.setIntegral_comp_smul_of_pos (volume : Measure E3) f _
      (inv_pos.mpr hp)]
    simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,inv_pow,inv_inv]
    rw [inv_smul_smul₀ (by positivity)]

def uncovered (L : ℕ) (e : ℝ) (D : Cov) (g m : ℂ) (X : Finset Blk) (φ : Field σ hσ Z) :=
  Complex.exp (-potential (blockRegion Z \ scaledRegion L X)
    (((L:ℝ)^e : ℝ) * g) (((L:ℝ)^((3+e)/2) : ℝ) * m) (D.Cp 0) φ)

theorem uncovered_eq (ho : Odd L) (e : ℝ) (D : Cov) (g m : ℂ)
    (hz : ∀ z ∈ Z, z.lev = 1) (hx : X ⊆ kids L Z) (φ : Field σ hσ Z) :
    (∏ l ∈ kids L Z \ X, singleWeight g m (ctAt L e D) l
      (shrinkField ho (scalingDimension e) (fun _ h => (mem_kids ho (i := 0) hz).mp h) φ)) =
      uncovered L e D g m X φ := by
  let W := kids L Z \ X
  let f (z : Z) (r : E3) := coarseDensity L e g m (D.Cp 0) (fieldTrace φ z (zeroIndex 2) r)
  have hf (z : Z) : IntegrableOn (f z) (cb z.val) := by
    apply IntegrableOn.mono_set _ cb_sub_cube
    apply ContinuousOn.integrableOn_compact (cube_compact z.val.pos)
    have ht := ((fieldHasTraces φ).1 z (zeroIndex 2)).1
    unfold f coarseDensity wick4 wick2
    fun_prop
  have hw (x) (h : x ∈ W) := (mem_sdiff.mp h).1
  have hu (x) (h : x ∈ W) := (mem_kids ho (i := 0) hz).mp (hw x h)
  have hs := sum_scaled_cells ho (fun x h => kids_level ho (i := 0) hz x (hw x h)) hz hu f hf
  unfold uncovered
  rw [← scaled_erase ho (i := 0) hz hx,potential]
  change _ = Complex.exp (-∑ z : Z, ∫ r in scaledRegion L W ∩ cb z.val, f z r)
  rw [← hs,← sum_neg_distrib,Complex.exp_sum]
  rw [← prod_coe_sort W]
  refine prod_congr rfl fun l _ => ?_
  rw [singleWeight,dif_pos (hw _ l.property),ctAt,fine_potential_cell]
  exact hw _ l.property

variable {K₁ K₀ Kv CL A κ κ' c γ G e gbar : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D}
  (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
  (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ') (hh : 0 < activityRadius c gbar)

include H hk ha in
theorem LocalEstimates.uncovered_bounds (ho : Odd L)
    (hg : 0 < gbar) {g m : ℂ} (hc : InCouplingRange A gbar (1/6) g m)
    (hz : IsPoly L 1 Z) (X : Finset Blk) :
    let f := fun φ : Field σ hσ Z => uncovered L e D.cov g m X φ
    Regular f ∧ ∀ φ, fieldJet (activityRadius c gbar) f φ ≤ 2^Z.card ∧
      fieldJet (referenceRadius L e) f φ ≤ 2^Z.card := by
  intro f
  let Y := blockRegion Z \ scaledRegion L X
  have hy : MeasurableSet Y := (region_meas _).diff (scaled_meas ho.pos X)
  have h := (H.stability _ _ hz.2 Y hy Set.sdiff_subset g m hc).2.2
  refine ⟨((H.traceBound hk hz.2 ha).potential_regular hy _ _ _).neg.exp,fun φ => ⟨?_,?_⟩⟩
  · have hn : 0 ≤ quarticOn Y φ := sum_nonneg fun _ _ =>
      integral_nonneg fun _ => by positivity
    refine (stableJet h φ).trans ?_
    have hu : Real.exp (-(gbar/4) * quarticOn Y φ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hn)
    refine (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) hu)).trans_eq ?_
    rw [ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]
  · exact (h φ).2.trans (pow_le_pow_right₀ (by norm_num) (card_filter_le _ _))

end
end ConformalPhi4.BMS
