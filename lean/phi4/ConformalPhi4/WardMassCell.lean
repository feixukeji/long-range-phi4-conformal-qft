import ConformalPhi4.WardResponseFamily

/-! Averaging a Wick column over its half-open unit cell. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal ContDiff ComplexConjugate
namespace ConformalPhi4.BMS.Wick
noncomputable section
open Flow Flow.FC Tiling Classical Projection Spatial
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000
variable {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} (x : X)
  (B : TraceBound σ hσ X) {h : ℝ} (j : Power) (c : ℝ)
local notation "VX" => Field σ hσ X

def meanPoly (x : X) (j : Power) (c : ℝ) (φ : VX) :=
  ∫ z in cb x.val, poly x z j c φ

private def inside (x : X) (j : Power) (c : ℝ) (z : E3) : VX → ℂ :=
  if z ∈ cb x.val then poly x z j c else fun _ => 0

include B in
private lemma inside_jet (hh : 0 < h) (z : E3) (φ : VX) :
    JetBound h φ (inside x j c z) (size h φ ^ j.degree * j.cost c h) := by
  by_cases hz : z ∈ cb x.val
  · simp only [inside,if_pos hz]
    exact ⟨regular x (cb_sub_cube hz) j B c,budget x (cb_sub_cube hz) j B c hh φ⟩
  simp only [inside,if_neg hz]
  exact ⟨Regular.const _,(fieldJet_const_le φ h (0:ℂ)).trans (by simp)⟩

include B in
private lemma inside_meas (i : ℕ) (hi : i ≤ 9) (φ : VX) :
    AEStronglyMeasurable (fun z => iteratedFDeriv ℝ i (inside x j c z) φ)
      (volume.restrict (cb x.val)) := by
  let F : (VX →L[ℝ] ℝ) × VX → ℂ := fun p => (j.poly c (p.1 p.2) : ℂ)
  have hF : ContDiff ℝ 9 F := by
    have h : ContDiff ℝ 9 (j.poly c) := by
      change ContDiff ℝ 9 (fun y => j.poly c y)
      cases j <;> simp only [Power.poly,wick2,wick4] <;> fun_prop
    exact Complex.ofRealCLM.contDiff.comp (h.comp (contDiff_fst.clm_apply contDiff_snd))
  let a (z : ↥(cb x.val)) : ↥(cube x.val.pos) := ⟨z.val,cb_sub_cube z.property⟩
  have ha : Continuous a := continuous_subtype_val.subtype_mk _
  have aux {E : Type} [NormedAddCommGroup E] {w : E3 → E} (hw : ContinuousOn w (cb x.val)) :
      AEStronglyMeasurable w (volume.restrict (cb x.val)) := hw.aestronglyMeasurable (cb_meas _)
  refine aux (E := VX [×i]→L[ℝ] ℂ) ?_
  rw [continuousOn_iff_continuous_domRestrict]
  refine ((parameter_jet hF i hi φ).comp ((continuous_evalOn x B).comp ha)).congr fun z => ?_
  have he : inside (hσ := hσ) x j c z.val = fun ψ => F (evalOn x B (a z),ψ) := by
    funext ψ; rw [inside,if_pos z.property]; rfl
  simp only [Set.domRestrict_apply,he,Function.comp_apply]

include B in
theorem mean_budget (hh : 0 < h) :
    Regular (meanPoly (hσ := hσ) x j c) ∧
    Budget h j.degree (meanPoly (hσ := hσ) x j c) (j.cost c h) := by
  choose K hK using fun z => (inside_jet x B j c hh z 0).1
  have hd : SharpDom (volume.restrict (cb x.val)) K := by
    refine SharpDom.of_jet hh ?_ ?_
    · intro i hi φ
      simp only [hK]
      exact inside_meas x B j c i hi φ
    intro φ
    obtain ⟨C,hC,hs⟩ := size_locally B hh φ
    let q := C^j.degree * j.cost c h
    have hq : q ≠ ⊤ := ENNReal.mul_ne_top (by finiteness) (j.cost_fin _ _)
    refine ⟨_,hs,_,integrable_const q.toReal,fun _ => ENNReal.toReal_nonneg,fun z ψ hψ => ?_⟩
    rw [hK,ENNReal.ofReal_toReal hq]
    exact (inside_jet x B j c hh z ψ).2.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le hψ _) zero_le)
  have he : meanPoly (hσ := hσ) x j c = fun φ => ∫ z in cb x.val, K z φ := by
    funext φ
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (cb_meas x.val)] with z hz
    rw [hK,inside,if_pos hz]
  rw [he]
  refine ⟨⟨hd.average B,rfl⟩,fun φ => ?_⟩
  refine (hd.average_jet B h φ).trans ((lintegral_mono (g := fun _ =>
    size h φ^j.degree * j.cost c h) fun z => ?_).trans ?_)
  · rw [hK]; exact (inside_jet x B j c hh z φ).2
  rw [lintegral_const,Measure.restrict_apply_univ,cb_vol,mul_one]

end
end ConformalPhi4.BMS.Wick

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

def cellData (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (j : Power) : Data A :=
  fun X φ => if hx : Δ₀ ∈ X then
    if X = {Δ₀} then meanPoly ⟨Δ₀,hx⟩ j (variance₀ A) φ *
      Complex.exp (-potentialAt A g m n X φ) else 0
    else 0

lemma cellData_off (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (j : Power) (h : X ≠ {Δ₀}) :
    cellData A g m n j X = fun _ => 0 := by
  funext φ; unfold cellData; split_ifs <;> rfl

lemma cellData_at (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (j : Power) :
    cellData A g m n j {Δ₀} = fun φ =>
      meanPoly (Wick.anchor Δ₀) j (variance₀ A) φ * Complex.exp (-potentialAt A g m n {Δ₀} φ) := by
  funext φ; rw [cellData,dif_pos (mem_singleton_self _),if_pos rfl]; rfl

lemma cell_cost (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (j : Power) (h : ℝ) (k : Option ℝ) :
    globalCost P.L 0 0 h k (cellData A g m n j) ≤
      ENNReal.ofReal ((P.L:ℝ)^5) * localCost h k (cellData A g m n j {Δ₀}) := by
  refine (single_cost (y := Δ₀) (F := cellData A g m n j)
    (fun _ _ hx => cellData_off _ _ _ _ _ hx)).trans_eq ?_
  simp [polymerWeight]

lemma cellData_real (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (j : Power) :
    RealData (cellData A g m n j) := by
  intro Y φ
  obtain ⟨hg,hm,_⟩ := A.input_real g m n
  unfold cellData
  split_ifs <;> simp only [map_mul,map_zero,← Complex.exp_conj,map_neg,potentialAt,
    potential_real (Complex.conj_eq_iff_im.mpr hg) (Complex.conj_eq_iff_im.mpr hm),
    meanPoly,← integral_conj,Wick.poly,Complex.conj_ofReal]

include F in
theorem cell_exists (n : ℕ) (j : Power) :
    ∃ w : A.RealV, w.val.val = cellData A g m n j ∧ Anchored.starNorm w.val ≤ vectorT P ∧ ε * Anchored.size w.val ≤ vectorH P j := by
  let x := Wick.anchor Δ₀
  have hx : IsPoly P.L 0 {Δ₀} := single_poly P.L rfl
  have ht := A.trace_bound hx.2
  let v := variance₀ A
  have hε := A.S.small.range.1
  have hε' := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have hs := (A.local_est.stability _ _ hx.2 (blockRegion {Δ₀}) (region_meas _)
    (Set.Subset.refl _) _ _ (F.critical.couplings F.small.1.1 n)).1
  rw [potential_full] at hs
  have hv : Regular (potentialAt A g m n {Δ₀}) := ht.potential_regular MeasurableSet.univ _ _ _
  obtain ⟨hr,hq⟩ := mean_budget x ht j v A.radius_pos
  have hp := zero_lt_one.trans_le A.ref_one
  have hh := fieldNorm_le_of_jet (power_stable_reg A.local_est P.κp.le A.S.pos hx
    (by simp) P.cp j.degree_le hr hv hs hq)
  have hz := (fieldJet_mul_le hr hv.neg.exp hp.le 0).trans
    (mul_le_mul (mean_budget x ht j v hp).2.zero (star_stable hs 0) zero_le zero_le)
  have hf := ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) (j.cost_fin _ _)) hh
  have hf' := ne_top_of_le_ne_top (ENNReal.mul_ne_top (j.cost_fin _ _) (by finiteness)) hz
  have hw : Anchored P.L A.S.rg.h A.S.rg.t P.κ Δ₀ (cellData A g m n j) := by
    refine ⟨fun Y hY => ?_,fun Y hY => ?_,fun Y => ?_,?_,?_⟩
    · have he : Y ≠ {Δ₀} := fun e => hY (e.symm ▸ hx)
      rw [cellData_off _ _ _ _ _ he]
      exact fun _ => rfl
    · exact fun _ => dif_neg hY
    · by_cases e : Y = {Δ₀}
      · subst Y; rw [cellData_at]; exact hr.mul hv.neg.exp
      rw [cellData_off _ _ _ _ _ e]; exact Regular.const _
    · refine ne_top_of_le_ne_top ?_ (cell_cost A g m n j A.S.rg.h (some P.κ))
      rw [cellData_at]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf
    refine ne_top_of_le_ne_top ?_ (cell_cost A g m n j A.S.rg.t none)
    rw [cellData_at]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf'
  let w : A.V Δ₀ := ⟨cellData A g m n j,hw⟩
  obtain ⟨h₀,h₁⟩ := vector_pos P j
  have hL := zero_lt_one.trans P.L1
  have hn := N.lo_pos
  have hc := P.cp
  have hg := Projection.growth_pos P.cp P.G j.degree
  have hb := ceiling_pos N.kp.le (by positivity : 0 ≤ P.c^4/N.lo)
  have hb' := ceiling_pos N.kp.le (by positivity : (0:ℝ) ≤ (P.L:ℝ)^4)
  refine ⟨⟨w,cellData_real A g m n j⟩,rfl,?_,?_⟩
  · apply (ENNReal.ofReal_le_ofReal_iff h₁.le).mp
    rw [Anchored.star_eq]
    have h₁ := cell_cost A g m n j A.S.rg.t none
    rw [cellData_at] at h₁
    refine (h₁.trans (mul_le_mul_of_nonneg_left hz zero_le)).trans ?_
    rw [card_singleton,pow_one,vectorT,ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ (P.L:ℝ)^5),
      ENNReal.ofReal_mul hb'.le,ENNReal.ofReal_ofNat]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (reference_cost P.L1.le hε' A.c_bound j) zero_le) zero_le
  apply (ENNReal.ofReal_le_ofReal_iff h₀.le).mp
  rw [ENNReal.ofReal_mul hε.le,Anchored.size_eq]
  have h₁ := cell_cost A g m n j A.S.rg.h (some P.κ)
  rw [cellData_at] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left hh zero_le)
  refine (mul_le_mul_of_nonneg_left h₂ zero_le).trans ?_
  rw [card_singleton,pow_one,mul_left_comm,mul_left_comm (ENNReal.ofReal ε),vectorH,
    ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ (P.L:ℝ)^5),
    ENNReal.ofReal_mul (by positivity : 0 ≤ Projection.growth P.c P.G j.degree * 2),
    ENNReal.ofReal_mul hg.le,ENNReal.ofReal_ofNat]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (live_cost P.cp hε hε' N.lo_pos A.S.estimates.1 A.c_bound j) zero_le) zero_le

def cellVector (n : ℕ) (j : Power) := (F.cell_exists n j).choose

lemma cell_eq (n : ℕ) (j : Power) : (F.cellVector n j).val.val = cellData A g m n j :=
  (F.cell_exists n j).choose_spec.1

lemma cell_bound (n : ℕ) (j : Power) : A.combined (F.cellVector n j).val ≤ readPrice P j :=
  max_le_max (F.cell_exists n j).choose_spec.2.1
    ((mul_le_mul_of_nonneg_right (show ε^2 ≤ ε by nlinarith [A.S.small.range.1,A.S.small.range.2])
      (apply_nonneg _ _)).trans (F.cell_exists n j).choose_spec.2.2)

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics.Frame
