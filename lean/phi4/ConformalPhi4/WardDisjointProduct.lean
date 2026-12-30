import ConformalPhi4.WardJetProduct

/-! Product estimates on subpolymers evaluated in the field of a common region. -/
open Finset
open scoped ENNReal
namespace ConformalPhi4.BMS
noncomputable section
open Tiling Flow Flow.FC Classical

variable {σ : ℕ} {hσ : 2 ≤ σ} {X Y : Finset Blk} {h κ : ℝ}

theorem fieldJet_const_le (x : Field σ hσ X) (h : ℝ) (c : ℂ) :
    fieldJet h (fun _ => c) x ≤ ENNReal.ofReal ‖c‖ := by
  unfold fieldJet activityJet
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by decide))]
  · simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,ENNReal.ofReal_one,one_mul]
    exact iSup_le fun u => by simp
  · intro i _ hi
    simp [iteratedFDeriv_const_of_ne hi,sharp]

theorem fieldJet_prod_le {ι : Type*} {f : ι → Field σ hσ Y → ℂ} (hh : 0 ≤ h)
    (S : Finset ι) (hf : ∀ i ∈ S, Regular (f i)) (x : Field σ hσ Y) :
    fieldJet h (fun y => ∏ i ∈ S, f i y) x ≤ ∏ i ∈ S, fieldJet h (f i) x := by
  induction S using Finset.induction_on with
  | empty => simpa using fieldJet_const_le x h 1
  | @insert i S hi ih =>
    have hs := fun j hj => hf j (mem_insert_of_mem hj)
    simp only [prod_insert hi]
    exact (fieldJet_mul_le (hf i (mem_insert_self ..)) (Regular.prod S hs) hh x).trans
      (mul_le_mul_of_nonneg_left (ih hs) zero_le)

theorem fieldJet_restrict_le {f : Field σ hσ X → ℂ} (hf : Regular f) (hXY : X ⊆ Y)
    (h : ℝ) (x : Field σ hσ Y) :
    fieldJet h (fun y => f (restrictField hXY y)) x ≤ fieldJet h f (restrictField hXY x) := by
  obtain ⟨K,rfl⟩ := hf
  let A : Field σ hσ Y →L[ℝ] Field σ hσ X := ⟨_,continuous_restrictField hXY⟩
  unfold fieldJet activityJet
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ zero_le
  change sharp _ (iteratedFDeriv ℝ i (K.toFun ∘ A) x) ≤ _
  have hi' : i ≤ 9 := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [A.iteratedFDeriv_comp_right K.smooth x (by exact_mod_cast hi')]
  refine iSup_le fun u => ?_
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  exact sharp_eval_le _ _ fun j => (direction_restrictField hXY _).trans (u j).property

def readSub (K : ∀ X, Activity σ hσ X) (X : Finset Blk) (y : Field σ hσ Y) : ℂ :=
  if hx : X ⊆ Y then K X (restrictField hx y) else 0

theorem readSub_regular (K : ∀ X, Activity σ hσ X) (X Y : Finset Blk) :
    Regular (fun y : Field σ hσ Y => readSub K X y) := by
  unfold readSub
  by_cases h : X ⊆ Y
  · simp only [dif_pos h]
    exact (show Regular (K X).toFun from ⟨K X,rfl⟩).restrict h
  · simp only [dif_neg h]; exact Regular.const _

def regBlock (κ : ℝ) (φ : Field σ hσ Y) (x : Blk) : ℝ :=
  if hx : x ∈ Y then Real.exp (κ * ∑ a : {a // a ∈ mi σ},
    if a.val = 0 then 0 else ‖(φ.val.ofLp ⟨x,hx⟩).ofLp a‖ ^ 2) else 1

lemma regBlock_one (hk : 0 ≤ κ) (φ : Field σ hσ Y) (x : Blk) : 1 ≤ regBlock κ φ x := by
  unfold regBlock
  split
  · exact Real.one_le_exp (mul_nonneg hk (sum_nonneg fun _ _ => by split <;> simp))
  · exact le_rfl

lemma reg_restrict (κ : ℝ) (φ : Field σ hσ Y) (hXY : X ⊆ Y) :
    largeReg κ (restrictField hXY φ) = ∏ x ∈ X, regBlock κ φ x := by
  rw [largeReg,gradientEnergy,mul_sum,Real.exp_sum,← prod_coe_sort X]
  exact prod_congr rfl fun x _ => by rw [regBlock,dif_pos (hXY x.property)]; rfl

theorem fieldJet_disjoint (K : ∀ X, Activity σ hσ X) (hh : 0 ≤ h) (hk : 0 ≤ κ)
    (S : Finset (Finset Blk)) (hd : (↑S : Set (Finset Blk)).PairwiseDisjoint id)
    (hu : Polymer.U S ⊆ Y) (φ : Field σ hσ Y) :
    fieldJet h (fun y : Field σ hσ Y => ∏ X ∈ S, readSub K X y) φ ≤
      (∏ X ∈ S, fieldNorm h κ (K X)) * ENNReal.ofReal (largeReg κ φ) := by
  refine (fieldJet_prod_le hh S (fun X _ => readSub_regular K X Y) φ).trans ?_
  have hn (x) := zero_le_one.trans (regBlock_one hk φ x)
  have hr : (∏ X ∈ S, ENNReal.ofReal (∏ x ∈ X, regBlock κ φ x)) ≤
      ENNReal.ofReal (largeReg κ φ) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun X _ => prod_nonneg fun x _ => hn x),
      ← show (∏ x ∈ Polymer.U S, regBlock κ φ x) = ∏ X ∈ S, ∏ x ∈ X, regBlock κ φ x from prod_biUnion hd]
    refine ENNReal.ofReal_le_ofReal (le_trans (b := ∏ x ∈ Y, regBlock κ φ x) ?_ ?_)
    · exact prod_le_prod_of_subset_of_one_le hu (fun _ _ => hn _) (fun _ _ _ => regBlock_one hk φ _)
    · exact (reg_restrict κ φ (Subset.refl Y)).symm.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr zero_le)
  rw [← prod_mul_distrib]
  refine prod_le_prod' fun X hx => ?_
  have hX : X ⊆ Y := fun x h => hu (Polymer.mem_U.mpr ⟨X,hx,h⟩)
  simp only [readSub,dif_pos hX]
  rw [← reg_restrict κ φ hX]
  exact (fieldJet_restrict_le (show Regular (K X).toFun from ⟨K X,rfl⟩) hX h φ).trans
    (fieldJet_le_fieldNorm_mul _ _ _ _)


lemma fieldNorm_le_of_jet {f : Field σ hσ Y → ℂ} {b : ℝ≥0∞}
    (hf : ∀ φ, fieldJet h f φ ≤ b * ENNReal.ofReal (largeReg κ φ)) :
    fieldNorm h κ f ≤ b :=
  iSup_le fun φ => (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr
    (show 0 < largeReg κ φ from Real.exp_pos _)).ne' ENNReal.ofReal_ne_top).mpr (hf φ)

theorem fieldNorm_disjoint (K : ∀ X, Activity σ hσ X) (hh : 0 ≤ h) (hk : 0 ≤ κ)
    (S : Finset (Finset Blk)) (hd : (↑S : Set (Finset Blk)).PairwiseDisjoint id)
    (hu : Polymer.U S ⊆ Y) :
    fieldNorm h κ (fun y : Field σ hσ Y => ∏ X ∈ S, readSub K X y) ≤
      ∏ X ∈ S, fieldNorm h κ (K X) :=
  fieldNorm_le_of_jet (fieldJet_disjoint K hh hk S hd hu)

lemma fieldNorm_mul_bounded {f g : Field σ hσ Y → ℂ} (hf : Regular f) (hg : Regular g)
    (hh : 0 ≤ h) (κ : ℝ) {b : ℝ≥0∞} (hb : ∀ φ, fieldJet h g φ ≤ b) :
    fieldNorm h κ (fun φ => f φ * g φ) ≤ fieldNorm h κ f * b := by
  apply fieldNorm_le_of_jet
  intro φ
  rw [mul_right_comm]
  exact (fieldJet_mul_le hf hg hh φ).trans (mul_le_mul
    (fieldJet_le_fieldNorm_mul _ _ _ _) (hb φ) zero_le zero_le)

end
end ConformalPhi4.BMS
