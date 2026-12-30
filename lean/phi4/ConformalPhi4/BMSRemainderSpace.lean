import ConformalPhi4.BMSActivityAlgebra
import ConformalPhi4.BMSEstimates

/-! The real linear space of remainders with both B0 norms finite. -/

open Finset
open scoped ENNReal

namespace ConformalPhi4.BMS

open Flow Tiling

theorem polymerNorm_mono_poly {L j : ℕ} {p : ℝ} {u v : Finset Blk → ℝ≥0∞}
    (h : ∀ X, IsPoly L j X → u X ≤ v X) : polymerNorm L j p u ≤ polymerNorm L j p v := by
  unfold polymerNorm
  exact iSup_mono fun _ => ENNReal.tsum_le_tsum fun X =>
    mul_le_mul_of_nonneg_left (h X.val X.property.1) zero_le

theorem polymerNorm_add_le (L j : ℕ) (p : ℝ) (u v : Finset Blk → ℝ≥0∞) :
    polymerNorm L j p (u + v) ≤ polymerNorm L j p u + polymerNorm L j p v := by
  classical
  unfold polymerNorm
  refine iSup_le fun x => ?_
  simp only [Pi.add_apply, mul_add, ENNReal.tsum_add]
  exact add_le_add
    (le_iSup (fun x : {x : Blk // x.lev = j} =>
      ∑' X : {X // IsPoly L j X ∧ x.val ∈ X}, polymerWeight L p X.val * u X.val) x)
    (le_iSup (fun x : {x : Blk // x.lev = j} =>
      ∑' X : {X // IsPoly L j X ∧ x.val ∈ X}, polymerWeight L p X.val * v X.val) x)

theorem polymerNorm_mul (L j : ℕ) (p : ℝ) (c : ℝ≥0∞) (u : Finset Blk → ℝ≥0∞) :
    polymerNorm L j p (fun X => c * u X) = c * polymerNorm L j p u := by
  classical
  unfold polymerNorm
  simp_rw [mul_left_comm (polymerWeight L p _) c, ENNReal.tsum_mul_left, ENNReal.mul_iSup]

variable {σ : ℕ} {hσ : 2 ≤ σ}

abbrev RemainderData (σ : ℕ) (hσ : 2 ≤ σ) := ∀ X : Finset Blk, Field σ hσ X → ℂ

/-- The unweighted coordinates of an admissible real remainder. -/
structure RemainderClass (L j : ℕ) (h κ hstar : ℝ) (R : RemainderData σ hσ) : Prop where
  support : SupportedOnPolymers L j R
  symmetry : RemainderSymmetry L j R
  regular : ∀ X, IsPoly L j X → ∃ A : Activity σ hσ X, A.toFun = R X
  real : ∀ X φ, (R X φ).im = 0
  field : globalFieldNorm L j 0 h κ R ≠ ⊤
  zeroField : globalZeroNorm L j 0 hstar R ≠ ⊤

private theorem RemainderClass.field_add {L j : ℕ} {h κ hstar : ℝ} {R S : RemainderData σ hσ}
    (hR : RemainderClass L j h κ hstar R) (hS : RemainderClass L j h κ hstar S) :
    globalFieldNorm L j 0 h κ (R + S) ≤ globalFieldNorm L j 0 h κ R + globalFieldNorm L j 0 h κ S := by
  unfold globalFieldNorm
  refine (polymerNorm_mono_poly (v := (fun X => fieldNorm h κ (R X)) + (fun X => fieldNorm h κ (S X))) ?_).trans
    (polymerNorm_add_le L j 0 _ _)
  intro X hX
  obtain ⟨A, hA⟩ := hR.regular X hX
  obtain ⟨B, hB⟩ := hS.regular X hX
  simp only [Pi.add_apply, ← hA, ← hB]
  exact fieldNorm_add_le h κ A B

private theorem RemainderClass.zeroField_add {L j : ℕ} {h κ hstar : ℝ} {R S : RemainderData σ hσ}
    (hR : RemainderClass L j h κ hstar R) (hS : RemainderClass L j h κ hstar S) :
    globalZeroNorm L j 0 hstar (R + S) ≤ globalZeroNorm L j 0 hstar R + globalZeroNorm L j 0 hstar S := by
  unfold globalZeroNorm
  refine (polymerNorm_mono_poly (v := (fun X => zeroFieldNorm hstar (R X)) + (fun X => zeroFieldNorm hstar (S X))) ?_).trans
    (polymerNorm_add_le L j 0 _ _)
  intro X hX
  obtain ⟨A, hA⟩ := hR.regular X hX
  obtain ⟨B, hB⟩ := hS.regular X hX
  simp only [Pi.add_apply, ← hA, ← hB]
  exact fieldJet_add_le A B hstar 0

private theorem RemainderClass.field_smul {L j : ℕ} {h κ hstar : ℝ} {R : RemainderData σ hσ}
    (hR : RemainderClass L j h κ hstar R) (a : ℝ) :
    globalFieldNorm L j 0 h κ (a • R) ≤ ENNReal.ofReal ‖a‖ * globalFieldNorm L j 0 h κ R := by
  unfold globalFieldNorm
  rw [← polymerNorm_mul]
  apply polymerNorm_mono_poly
  intro X hX
  obtain ⟨A, hA⟩ := hR.regular X hX
  simp only [Pi.smul_apply, ← hA]
  exact fieldNorm_smul_le h κ a A

private theorem RemainderClass.zeroField_smul {L j : ℕ} {h κ hstar : ℝ} {R : RemainderData σ hσ}
    (hR : RemainderClass L j h κ hstar R) (a : ℝ) :
    globalZeroNorm L j 0 hstar (a • R) ≤ ENNReal.ofReal ‖a‖ * globalZeroNorm L j 0 hstar R := by
  unfold globalZeroNorm
  rw [← polymerNorm_mul]
  apply polymerNorm_mono_poly
  intro X hX
  obtain ⟨A, hA⟩ := hR.regular X hX
  simp only [Pi.smul_apply, ← hA]
  exact fieldJet_smul_le a A hstar 0

/-- Admissible real remainders form a real submodule of the field function families. -/
noncomputable def remainderSpace (L j : ℕ) (h κ hstar : ℝ) : Submodule ℝ (RemainderData σ hσ) where
  carrier := {R | RemainderClass L j h κ hstar R}
  zero_mem' := by
    refine ⟨(fun _ _ _ => rfl), ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩,
      ?_, fun _ _ => rfl, ?_, ?_⟩
    · intro X _
      exact ⟨⟨fun _ => 0, contDiff_const, by simp [sharp], by simp [sharp]⟩, rfl⟩
    · exact (zeroPolymerNorms L j 0 h κ).1.trans_ne ENNReal.zero_ne_top
    · exact (zeroPolymerNorms L j 0 hstar κ).2.trans_ne ENNReal.zero_ne_top
  add_mem' := by
    intro R S hR hS
    change RemainderClass L j h κ hstar R at hR
    change RemainderClass L j h κ hstar S at hS
    refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_,
      ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hR.field, hS.field⟩) (hR.field_add hS),
      ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hR.zeroField, hS.zeroField⟩) (hR.zeroField_add hS)⟩
    · intro X hX φ
      simp only [Pi.add_apply, hR.support X hX, hS.support X hX, add_zero]
    · intro X hX φ
      simp only [Pi.add_apply, hR.symmetry.even X hX, hS.symmetry.even X hX]
    · intro X hX y φ ψ hrel
      simp only [Pi.add_apply, hR.symmetry.translation X hX y φ ψ hrel, hS.symmetry.translation X hX y φ ψ hrel]
    · intro X hX i φ ψ hrel
      simp only [Pi.add_apply, hR.symmetry.reflection X hX i φ ψ hrel, hS.symmetry.reflection X hX i φ ψ hrel]
    · intro X hX
      obtain ⟨A, hA⟩ := hR.regular X hX
      obtain ⟨B, hB⟩ := hS.regular X hX
      exact ⟨A.add B, by simp only [Activity.add, Pi.add_apply, hA, hB]; rfl⟩
    · intro X φ
      simp only [Pi.add_apply, Complex.add_im, hR.real, hS.real, add_zero]
  smul_mem' := by
    intro a R hR
    change RemainderClass L j h κ hstar R at hR
    refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_,
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hR.field) (hR.field_smul a),
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hR.zeroField) (hR.zeroField_smul a)⟩
    · intro X hX φ
      simp only [Pi.smul_apply, hR.support X hX, smul_zero]
    · intro X hX φ
      simp only [Pi.smul_apply, hR.symmetry.even X hX]
    · intro X hX y φ ψ hrel
      simp only [Pi.smul_apply, hR.symmetry.translation X hX y φ ψ hrel]
    · intro X hX i φ ψ hrel
      simp only [Pi.smul_apply, hR.symmetry.reflection X hX i φ ψ hrel]
    · intro X hX
      obtain ⟨A, hA⟩ := hR.regular X hX
      exact ⟨A.smul a, by simp only [Activity.smul, Pi.smul_apply, hA]; rfl⟩
    · intro X φ
      simp only [Pi.smul_apply, Complex.real_smul, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
        hR.real, mul_zero, zero_mul, zero_add]


variable {L j : ℕ} {h κ hstar : ℝ}

/-- The B13 double norm before taking its finite real value. -/
noncomputable def remainderENorm (E : ℝ) (R : remainderSpace (σ := σ) (hσ := hσ) L j h κ hstar) : ℝ≥0∞ :=
  max (ENNReal.ofReal E * globalFieldNorm L j 0 h κ R.val) (globalZeroNorm L j 0 hstar R.val)

theorem remainderENorm_ne_top (E : ℝ) (R : remainderSpace (σ := σ) (hσ := hσ) L j h κ hstar) :
    remainderENorm E R ≠ ⊤ := by
  have hR : RemainderClass L j h κ hstar R.val := R.property
  exact (max_lt (lt_top_iff_ne_top.2 (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hR.field))
    (lt_top_iff_ne_top.2 hR.zeroField)).ne

theorem remainderENorm_add_le (E : ℝ) (R S : remainderSpace (σ := σ) (hσ := hσ) L j h κ hstar) :
    remainderENorm E (R + S) ≤ remainderENorm E R + remainderENorm E S := by
  have hR : RemainderClass L j h κ hstar R.val := R.property
  have hS : RemainderClass L j h κ hstar S.val := S.property
  apply max_le
  · change ENNReal.ofReal E * globalFieldNorm L j 0 h κ (R.val + S.val) ≤ _
    refine (mul_le_mul_of_nonneg_left (hR.field_add hS) zero_le).trans ?_
    rw [mul_add]
    exact add_le_add (le_max_left _ _) (le_max_left _ _)
  · change globalZeroNorm L j 0 hstar (R.val + S.val) ≤ _
    exact (hR.zeroField_add hS).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

theorem remainderENorm_smul_le (E a : ℝ) (R : remainderSpace (σ := σ) (hσ := hσ) L j h κ hstar) :
    remainderENorm E (a • R) ≤ ENNReal.ofReal ‖a‖ * remainderENorm E R := by
  have hR : RemainderClass L j h κ hstar R.val := R.property
  apply max_le
  · change ENNReal.ofReal E * globalFieldNorm L j 0 h κ (a • R.val) ≤ _
    refine (mul_le_mul_of_nonneg_left (hR.field_smul a) zero_le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le
  · change globalZeroNorm L j 0 hstar (a • R.val) ≤ _
    exact (hR.zeroField_smul a).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le)

private theorem activity_value_le_jet {X : Finset Blk} (K : Field σ hσ X → ℂ)
    (h : ℝ) (φ : Field σ hσ X) : ENNReal.ofReal ‖K φ‖ ≤ fieldJet h K φ := by
  have hs : ENNReal.ofReal ‖K φ‖ ≤ sharp (directionNorm σ hσ X) (iteratedFDeriv ℝ 0 K φ) := by
    unfold sharp
    have hsup := le_iSup (fun f : Fin 0 → {u : Field σ hσ X // directionNorm σ hσ X u ≤ 1} =>
      ENNReal.ofReal ‖iteratedFDeriv ℝ 0 K φ (fun i => (f i).val)‖)
      (fun i => Fin.elim0 i)
    simpa only [iteratedFDeriv_zero_apply] using hsup
  refine hs.trans ?_
  unfold fieldJet activityJet
  have ha := single_le_sum
    (f := fun n => ENNReal.ofReal (h ^ n / n.factorial) * sharp (directionNorm σ hσ X) (iteratedFDeriv ℝ n K φ))
    (fun _ _ => zero_le) (show 0 ∈ range 10 by decide)
  simpa using ha

private theorem remainderENorm_eq_zero (hL : 1 ≤ L) {E : ℝ} (hE : 0 < E)
    (R : remainderSpace (σ := σ) (hσ := hσ) L j h κ hstar) (h0 : remainderENorm E R = 0) : R = 0 := by
  have hc : RemainderClass L j h κ hstar R.val := R.property
  have hf : globalFieldNorm L j 0 h κ R.val = 0 := by
    have hm : ENNReal.ofReal E * globalFieldNorm L j 0 h κ R.val = 0 := by
      apply le_antisymm _ zero_le
      exact (le_max_left _ _).trans h0.le
    exact (mul_eq_zero.mp hm).resolve_left (ENNReal.ofReal_pos.2 hE).ne'
  apply Subtype.ext
  funext X φ
  by_cases hX : IsPoly L j X
  · have ht := le_polymerNorm hL (by norm_num : (0 : ℝ) ≤ 0) hX
      (fun X => fieldNorm h κ (R.val X))
    have hnorm : fieldNorm h κ (R.val X) = 0 := le_antisymm (ht.trans hf.le) zero_le
    have hφ := le_iSup (fun ψ => fieldJet h (R.val X) ψ / ENNReal.ofReal (largeReg κ ψ)) φ
    have hdiv : fieldJet h (R.val X) φ / ENNReal.ofReal (largeReg κ φ) = 0 :=
      le_antisymm (hφ.trans hnorm.le) zero_le
    have hjet : fieldJet h (R.val X) φ = 0 := by
      rw [div_eq_mul_inv] at hdiv
      exact (mul_eq_zero.mp hdiv).resolve_right (ENNReal.inv_ne_zero.2 ENNReal.ofReal_lt_top.ne)
    exact norm_eq_zero.mp (le_antisymm ((ENNReal.ofReal_eq_zero.1
      (le_antisymm ((activity_value_le_jet _ _ _).trans hjet.le) zero_le))) (norm_nonneg _))
  · exact hc.support X hX φ

/-- With positive large-field weight, the double norm equips the real remainder space
with a normed additive group. -/
noncomputable def remainderGroupNorm (hL : 1 ≤ L) {E : ℝ} (hE : 0 < E) :
    AddGroupNorm (remainderSpace (σ := σ) (hσ := hσ) L j h κ hstar) where
  toFun R := (remainderENorm E R).toReal
  map_zero' := by
    change (max (ENNReal.ofReal E * globalFieldNorm (σ := σ) (hσ := hσ) L j 0 h κ (fun _ _ => 0))
      (globalZeroNorm (σ := σ) (hσ := hσ) L j 0 hstar (fun _ _ => 0))).toReal = 0
    rw [(zeroPolymerNorms L j 0 h κ).1, (zeroPolymerNorms L j 0 hstar κ).2, mul_zero, max_self, ENNReal.toReal_zero]
  add_le' R S := by
    have hR := remainderENorm_ne_top E R
    have hS := remainderENorm_ne_top E S
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hR, hS⟩) (remainderENorm_add_le E R S)).trans_eq
      (ENNReal.toReal_add hR hS)
  neg' R := by
    have hneg (S : remainderSpace (σ := σ) (hσ := hσ) L j h κ hstar) :
        remainderENorm E (-S) ≤ remainderENorm E S := by
      have h := remainderENorm_smul_le E (-1) S
      rw [show (-1 : ℝ) • S = -S from neg_one_smul ℝ S] at h
      simpa using h
    have he : remainderENorm E (-R) = remainderENorm E R := le_antisymm (hneg R) (by simpa using hneg (-R))
    exact congrArg ENNReal.toReal he
  eq_zero_of_map_eq_zero' R h := by
    exact remainderENorm_eq_zero hL hE R (((ENNReal.toReal_eq_zero_iff _).1 h).resolve_right
      (remainderENorm_ne_top E R))

/-- The scalar norm estimate used to equip the remainder space with its real normed-space structure. -/
theorem remainderGroupNorm_smul_le (hL : 1 ≤ L) {E : ℝ} (hE : 0 < E)
    (a : ℝ) (R : remainderSpace (σ := σ) (hσ := hσ) L j h κ hstar) :
    remainderGroupNorm hL hE (a • R) ≤ ‖a‖ * remainderGroupNorm hL hE R := by
  change (remainderENorm E (a • R)).toReal ≤ ‖a‖ * (remainderENorm E R).toReal
  rw [← ENNReal.toReal_ofReal (norm_nonneg a), ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (remainderENorm_ne_top E R))
    (remainderENorm_smul_le E a R)

noncomputable def remainderNormedAddCommGroup (hL : 1 ≤ L) {E : ℝ} (hE : 0 < E) :
    NormedAddCommGroup (remainderSpace (σ := σ) (hσ := hσ) L j h κ hstar) :=
  AddGroupNorm.toNormedAddCommGroup (remainderGroupNorm hL hE)

/-- The B13 space with the combined large-field and kernel norm. -/
@[instance_reducible] noncomputable def remainderNormedSpace (hL : 1 ≤ L) {E : ℝ} (hE : 0 < E) :
    letI := remainderNormedAddCommGroup (σ := σ) (hσ := hσ) (j := j) (h := h) (κ := κ) (hstar := hstar) hL hE
    NormedSpace ℝ (remainderSpace (σ := σ) (hσ := hσ) L j h κ hstar) := by
  letI := remainderNormedAddCommGroup (σ := σ) (hσ := hσ) (j := j) (h := h) (κ := κ) (hstar := hstar) hL hE
  exact
    { toModule := inferInstanceAs (Module ℝ (remainderSpace (σ := σ) (hσ := hσ) L j h κ hstar))
      norm_smul_le := fun a R => remainderGroupNorm_smul_le hL hE a R }

/-- B12 lands in the real remainder space for every admissible real input. -/
theorem StepEstimates.concreteRemainderClass
    {K₁ K₀ Cₗ A κ κ' c cₗ extractSmall extractRadius ε gbar p η δ : ℝ}
    {hL : Odd L} {D : CovarianceData K₁ σ L ε} {M : FluctuationLaw D}
    (H : StepEstimates K₁ K₀ Cₗ A κ κ' c cₗ extractSmall extractRadius σ L hσ hL ε gbar p η D M)
    (u : StepInput σ hσ) (v : WeightedKernels) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 6)
    (hu : InStepRange L A A κ c ε gbar δ η u) (hv : CovarianceKernels L ε D.cov v)
    (hr : RealInput L 0 u) :
    RemainderClass L 1 (activityRadius c gbar) κ (referenceRadius L ε)
      (concreteStep L hL (scalingDimension ε) D.cov M.P id v u).R := by
  have hs := concreteStep_supported L hL (scalingDimension ε) D.cov M.P id v u
  obtain ⟨hregular, hsymmetry, hreal⟩ := H.stepRegularity δ u v hδ hδ' hu hv
  obtain ⟨hfield, hzero⟩ := H.stepRemainders δ u v hδ hδ' hu hv
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu.activity
  have hz := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu.zeroActivity
  refine ⟨hs, hsymmetry, hregular, ?_, ?_, ?_⟩
  · intro X φ
    by_cases hX : IsPoly L 1 X
    · exact (hreal hr).2.2.2 X hX φ
    · rw [hs X hX φ, Complex.zero_im]
  · exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf, ENNReal.ofReal_ne_top⟩) hfield
  · exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.add_ne_top.2 ⟨hz, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf⟩),
        ENNReal.ofReal_ne_top⟩) hzero

end ConformalPhi4.BMS
