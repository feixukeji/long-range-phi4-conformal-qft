import ConformalPhi4.WardFieldParity
import ConformalPhi4.WardUnitOrbit

/-! The parity projection on marked spaces and its commutation with both maps. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 650000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {y : Blk} {X Y Z : Finset Blk} {p : ℝ}
variable {h t κ : ℝ}

lemma fieldJet_neg_le {f : Field σ hσ X → ℂ} (hf : Regular f) (r : ℝ) (φ : Field σ hσ X) :
    fieldJet r (fun ψ => f (-ψ)) φ ≤ fieldJet r f (-φ) := by
  obtain ⟨K,rfl⟩ := hf
  let S := -(ContinuousLinearMap.id ℝ (Field σ hσ X))
  unfold fieldJet activityJet
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ zero_le
  change sharp _ (iteratedFDeriv ℝ i (K.toFun ∘ S) φ) ≤ _
  have hi' : i ≤ 9 := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [S.iteratedFDeriv_comp_right K.smooth φ (by exact_mod_cast hi')]
  refine iSup_le fun u => ?_
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  exact sharp_eval_le _ _ fun j => by simpa [S] using (u j).property

lemma largeReg_neg (κ : ℝ) (φ : Field σ hσ X) : largeReg κ (-φ) = largeReg κ φ := by
  simp [largeReg,gradientEnergy]

namespace Anchored

def flipData (f : RemainderData σ hσ) : RemainderData σ hσ := fun X φ => f X (-φ)

lemma flip_field {f : RemainderData σ hσ} (hf : Anchored L h t κ y f) :
    globalFieldNorm L 0 0 h κ (flipData f) ≤ globalFieldNorm L 0 0 h κ f := by
  refine polymerNorm_mono_poly fun X _ => iSup_le fun φ => ?_
  have h₁ := fieldJet_neg_le (hf.regular X) h φ
  refine (ENNReal.div_le_div_right h₁ _).trans ?_
  exact le_iSup_of_le (-φ) (by rw [largeReg_neg])

lemma flip_star {f : RemainderData σ hσ} (hf : Anchored L h t κ y f) :
    globalZeroNorm L 0 0 t (flipData f) ≤ globalZeroNorm L 0 0 t f :=
  polymerNorm_mono_poly fun X _ => (fieldJet_neg_le (hf.regular X) t 0).trans_eq (by
    rw [neg_zero]; rfl)

lemma flip_ok {f : RemainderData σ hσ} (hf : Anchored L h t κ y f) :
    Anchored L h t κ y (flipData f) := by
  refine ⟨fun X hx φ => hf.support X hx (-φ),fun X hx φ => hf.anchor X hx (-φ),
    fun X => ?_,ne_top_of_le_ne_top hf.field hf.flip_field,
    ne_top_of_le_ne_top hf.star hf.flip_star⟩
  exact (hf.regular X).pull (-(ContinuousLinearMap.id ℝ (Field σ hσ X)))
    (fun φ hφ => by simpa using hφ)

local notation "V" => (anchoredSpace σ hσ L h t κ y)

def flip : V →ₗ[ℝ] V where
  toFun v := ⟨_,(spec v).flip_ok⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem flip_val (v : V) (X) (φ) : (flip v).val X φ = v.val X (-φ) := rfl

@[simp] theorem flip_flip (v : V) : flip (flip v) = v := by
  apply Subtype.ext
  funext X φ
  simp

theorem flip_size_le (v : V) : size (flip v) ≤ size v := by
  apply (ENNReal.ofReal_le_ofReal_iff (apply_nonneg size v)).mp
  rw [size_eq,size_eq]; exact (spec v).flip_field

theorem flip_star_le (v : V) : starNorm (flip v) ≤ starNorm v := by
  apply (ENNReal.ofReal_le_ofReal_iff (apply_nonneg starNorm v)).mp
  rw [star_eq,star_eq]; exact (spec v).flip_star

def even : V →ₗ[ℝ] V := (1/2:ℝ) • (LinearMap.id + flip)

theorem even_apply (v : V) : even v = (1/2:ℝ) • (v + flip v) := rfl

private lemma avg_eq {E : Type} [AddCommGroup E] [Module ℝ E] (v w : E) :
    (1/2:ℝ) • (v+w) = v ↔ w = v := by
  constructor
  · intro he
    have h' := congrArg (fun x : E => (2:ℝ) • x) he
    rw [smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul,two_smul] at h'
    exact add_left_cancel h'
  · intro he
    rw [he,← two_smul ℝ,smul_smul,show (1/2:ℝ)*2 = 1 by norm_num,one_smul]

theorem even_iff (v : V) : even v = v ↔ flip v = v := avg_eq v (flip v)

@[simp] theorem even_even (v : V) : even (even v) = even v := by
  apply (even_iff _).mpr
  apply Subtype.ext
  funext X x
  change (1/2:ℝ) • (v.val X (-x) + v.val X (- -x)) = (1/2:ℝ) • (v.val X x + v.val X (-x))
  rw [neg_neg,add_comm]

theorem flip_relabel {i : ℕ} {f g : RemainderData σ hσ}
    (he : ∀ X, IsPoly L i X → ∀ φ, f X (-φ) = g X φ) (hl : 1 ≤ L) :
    flipData (relabelRemainder L 0 i f) = relabelRemainder L 0 i g := by
  funext X φ
  simp only [flipData,relabelRemainder]
  split_ifs with hx
  · rw [map_neg,he _ (isPoly_blockAtLayer hl hx)]
  · rfl

end Anchored
end
end ConformalPhi4.BMS

open MeasureTheory Finset Filter
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 1100000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}

open BMS.Anchored

theorem Operators.flip_comm (H : A.Critical g m) (T : Operators A g m C B k y)
    (v : A.V y) :
    T.free (flip v) = flip (T.free v) ∧ T.main (flip v) = flip (T.main v) := by
  obtain ⟨o,hf,hm⟩ := T.realize v
  obtain ⟨o',hf',hm'⟩ := T.realize (flip v)
  have hK (X) (φ) : o.K X (-φ) = o'.K X φ := by
    exact (congrFun (congrFun o.bulk X) (-φ)).trans ((stepInputK_neg (H.adm k).support
      (H.adm k).symmetry (A.J.D.C : E3 → ℝ) X φ).trans (congrFun (congrFun o'.bulk X) φ).symm)
  have hv (X) (φ) : A.representative v X (-φ) = (1:ℂ) * A.representative (flip v) X φ := by
    exact (congrFun (congrFun (rep_eq v) X) (-φ)).trans ((congrFun (congrFun (rep_eq (flip v)) X) φ).symm.trans (one_mul _).symm)
  constructor
  · refine hf'.trans (Eq.trans ?_ (congrArg Anchored.flip hf.symm))
    apply Subtype.ext
    refine o'.free_eq.trans (Eq.trans ?_ (congrArg flipData o.free_eq.symm))
    exact (flip_relabel (f := o.line.marked) (g := o'.line.marked) (i := 1) (fun X _ φ =>
      (o.line.marked_flip o'.line hK hv X φ).trans (one_mul _)) P.odd.pos).symm
  · refine hm'.trans (Eq.trans ?_ (congrArg Anchored.flip hm.symm))
    apply Subtype.ext
    refine o'.main_eq.trans (Eq.trans ?_ (congrArg flipData o.main_eq.symm))
    exact (flip_relabel (f := o.line.bare) (g := o'.line.bare) (i := 1) (fun X hx φ =>
      (o.line.bare_flip o'.line hv (rep_anchor v) (rep_anchor (flip v)) hx φ).trans
        (one_mul _)) P.odd.pos).symm

theorem Operators.parity (H : A.Critical g m) (T : Operators A g m C B k y) (v : A.V y) :
    T.free (even v) = even (T.free v) ∧ T.main (even v) = even (T.main v) := by
  obtain ⟨hf,hm⟩ := T.flip_comm H v
  simp only [even_apply,map_smul,map_add,hf,hm,and_self]

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
