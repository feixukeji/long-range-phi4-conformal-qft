import ConformalPhi4.WardPrincipal

/-! §3.1. The real normed space of complex-valued anchored activities.
No symmetry is imposed. The zero-field jet defines a seminorm. -/
open Finset
open scoped ENNReal
namespace ConformalPhi4.BMS
noncomputable section
open Tiling

variable {σ L : ℕ} {hσ : 2 ≤ σ} {y : Blk} {h t κ : ℝ}

theorem globalCost_smul (p h : ℝ) (q : Option ℝ) (r : ℝ) {F : RemainderData σ hσ}
    (hf : ∀ X, Regular (F X)) :
    globalCost L 0 p h q (r • F) ≤ ENNReal.ofReal ‖r‖ * globalCost L 0 p h q F := by
  unfold globalCost
  rw [← polymerNorm_mul]
  refine polymerNorm_mono_poly fun X _ => ?_
  obtain ⟨K,hK⟩ := hf X
  rw [Pi.smul_apply,← hK]
  cases q with
  | none => exact fieldJet_smul_le r K h 0
  | some k => exact fieldNorm_smul_le h k r K

structure Anchored (L : ℕ) (h t κ : ℝ) (y : Blk) (F : RemainderData σ hσ) : Prop where
  support : SupportedOnPolymers L 0 F
  anchor : ∀ X, y ∉ X → ∀ φ, F X φ = 0
  regular : ∀ X, Regular (F X)
  field : globalFieldNorm L 0 0 h κ F ≠ ⊤
  star : globalZeroNorm L 0 0 t F ≠ ⊤

lemma Anchored.add {F G : RemainderData σ hσ}
    (hf : Anchored L h t κ y F) (hg : Anchored L h t κ y G) : Anchored L h t κ y (F+G) := by
  refine ⟨fun X hx φ => by simp [hf.support _ hx,hg.support _ hx],
    fun X hx φ => by simp [hf.anchor _ hx,hg.anchor _ hx],
    fun X => (hf.regular X).add (hg.regular X),?_,?_⟩
  · refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf.field,hg.field⟩)
      ((polymerNorm_mono_poly ?_).trans (polymerNorm_add_le _ _ _ _ _))
    intro X _
    obtain ⟨K,hK⟩ := hf.regular X
    obtain ⟨J,hJ⟩ := hg.regular X
    simp only [Pi.add_apply,← hK,← hJ]
    exact fieldNorm_add_le h κ K J
  · refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf.star,hg.star⟩)
      ((polymerNorm_mono_poly ?_).trans (polymerNorm_add_le _ _ _ _ _))
    intro X _
    obtain ⟨K,hK⟩ := hf.regular X
    obtain ⟨J,hJ⟩ := hg.regular X
    simp only [Pi.add_apply,← hK,← hJ]
    exact fieldJet_add_le K J t 0

def anchoredSpace (σ : ℕ) (hσ : 2 ≤ σ) (L : ℕ) (h t κ : ℝ) (y : Blk) :
    Submodule ℝ (RemainderData σ hσ) where
  carrier := {F | Anchored L h t κ y F}
  zero_mem' := ⟨fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ => Regular.const 0,
    (zeroPolymerNorms L 0 0 h κ).1.trans_ne ENNReal.zero_ne_top,
    (zeroPolymerNorms L 0 0 t κ).2.trans_ne ENNReal.zero_ne_top⟩
  add_mem' := Anchored.add
  smul_mem' r F hF := by
    change Anchored L h t κ y F at hF
    refine ⟨fun X hx φ => by simp [hF.support _ hx],fun X hx φ => by simp [hF.anchor _ hx],?_,
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF.field)
        (globalCost_smul 0 h (some κ) r hF.regular),
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF.star)
        (globalCost_smul 0 t none r hF.regular)⟩
    intro X
    obtain ⟨K,hK⟩ := hF.regular X
    exact ⟨K.smul r,by rw [Pi.smul_apply,← hK]; rfl⟩

namespace Anchored
local notation "V" => (anchoredSpace σ hσ L h t κ y)

theorem spec (F : V) : Anchored L h t κ y F.val := F.property

set_option maxHeartbeats 800000 in
private theorem seminorm (r : ℝ) (q : Option ℝ)
    (hfin : ∀ F : V, globalCost L 0 0 r q F.val ≠ ⊤) :
    ∃ n : Seminorm ℝ V, ∀ F, n F = (globalCost L 0 0 r q F.val).toReal := by
  refine ⟨Seminorm.ofSMulLE (fun F => (globalCost L 0 0 r q F.val).toReal) ?_ ?_ ?_,
    fun _ => rfl⟩
  · have hz : globalCost L 0 0 r q (0 : RemainderData σ hσ) = 0 := by
      cases q with
      | none => exact (zeroPolymerNorms L 0 0 r 0).2
      | some k => exact (zeroPolymerNorms L 0 0 r k).1
    change (globalCost L 0 0 r q (0 : RemainderData σ hσ)).toReal = 0
    rw [hz,ENNReal.toReal_zero]
  · intro F G
    rw [← ENNReal.toReal_add (hfin F) (hfin G)]
    apply ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin F,hfin G⟩)
    change globalCost L 0 0 r q (F.val+G.val) ≤ _
    unfold globalCost
    refine le_trans (polymerNorm_mono_poly ?_) (polymerNorm_add_le _ _ _ _ _)
    intro X _
    obtain ⟨K,hK⟩ := (spec F).regular X
    obtain ⟨J,hJ⟩ := (spec G).regular X
    simp only [Pi.add_apply,← hK,← hJ]
    cases q with
    | none => exact fieldJet_add_le K J r 0
    | some k => exact fieldNorm_add_le r k K J
  · intro a F
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin F))
      (globalCost_smul 0 r q a (spec F).regular)).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg a)]

def starNorm : Seminorm ℝ V := (seminorm t none (fun F : V => (spec F).star)).choose
def size : Seminorm ℝ V := (seminorm h (some κ) (fun F : V => (spec F).field)).choose

theorem star_eq (F : V) : ENNReal.ofReal (starNorm F) = globalZeroNorm L 0 0 t F.val :=
  (congrArg ENNReal.ofReal ((seminorm t none (fun G : V => (spec G).star)).choose_spec F)).trans
    (ENNReal.ofReal_toReal (spec F).star)

theorem size_eq (F : V) : ENNReal.ofReal (size F) = globalFieldNorm L 0 0 h κ F.val :=
  (congrArg ENNReal.ofReal ((seminorm h (some κ) (fun G : V => (spec G).field)).choose_spec F)).trans
    (ENNReal.ofReal_toReal (spec F).field)

theorem separates (hl : 1 ≤ L) (F : V) (hf : size F = 0) : F = 0 := by
  have ht := size_eq F
  rw [hf,ENNReal.ofReal_zero] at ht
  apply Subtype.ext
  funext X x
  by_cases hx : IsPoly L 0 X
  · have hu := le_polymerNorm hl (by norm_num : (0:ℝ) ≤ 0) hx
      (fun Y => fieldNorm h κ (F.val Y))
    have h0 : fieldNorm h κ (F.val X) = 0 := le_antisymm (hu.trans_eq ht.symm) zero_le
    have hj := fieldJet_le_fieldNorm_mul h κ (F.val X) x
    rw [h0,zero_mul] at hj
    have hs := sharp_eval_le (p := directionNorm σ hσ X)
      (iteratedFDeriv ℝ 0 (F.val X) x) Fin.elim0 (fun i => Fin.elim0 i)
    have hb : ENNReal.ofReal ‖F.val X x‖ ≤ fieldJet h (F.val X) x := by
      rw [iteratedFDeriv_zero_apply] at hs
      refine hs.trans ?_
      have hsum := single_le_sum (f := fun j => ENNReal.ofReal (h^j/j.factorial) *
        sharp (directionNorm σ hσ X) (iteratedFDeriv ℝ j (F.val X) x))
        (fun _ _ => zero_le) (show 0 ∈ range 10 by decide)
      simpa [fieldJet,activityJet] using hsum
    exact norm_eq_zero.mp (le_antisymm
      (ENNReal.ofReal_eq_zero.mp (le_antisymm (hb.trans hj) zero_le)) (norm_nonneg _))
  · exact (spec F).support X hx x

def groupNorm (hl : 1 ≤ L) : AddGroupNorm V where
  toAddGroupSeminorm := size.toAddGroupSeminorm
  eq_zero_of_map_eq_zero' := separates hl

@[instance_reducible] def normedAdd (hl : 1 ≤ L) : NormedAddCommGroup V :=
  AddGroupNorm.toNormedAddCommGroup (groupNorm hl)

@[instance_reducible] def normedSpace (hl : 1 ≤ L) :
    letI := normedAdd (hσ := hσ) (h := h) (t := t) (κ := κ) (y := y) hl
    NormedSpace ℝ V := by
  letI := normedAdd (hσ := hσ) (h := h) (t := t) (κ := κ) (y := y) hl
  exact { toModule := inferInstanceAs (Module ℝ V)
          norm_smul_le := fun a F => (map_smul_eq_mul size a F).le }

end Anchored
end
end ConformalPhi4.BMS
