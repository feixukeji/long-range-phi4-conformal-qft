import ConformalPhi4.WardJetFamily
import ConformalPhi4.WardShift

/-! Canonical activity algebra. The estimates use the direction seminorm in each slot. -/

open Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.BMS
noncomputable section
open Tiling

variable {σ : ℕ} {hσ : 2 ≤ σ} {X Y : Finset Blk}
local notation "V" => Field σ hσ X
local notation "p" => directionNorm σ hσ X

theorem Activity.uniform (K : Activity σ hσ X) :
    UniformJets p 9 (fun _ : Unit => K.toFun) := by
  refine ⟨fun _ => K.smooth, fun j hj => ⟨fun x => ?_,fun x ε he => ?_⟩⟩
  · refine ⟨(sharp p (iteratedFDeriv ℝ j K x)).toReal, ENNReal.toReal_nonneg,fun u => ?_⟩
    exact (ENNReal.ofReal_le_iff_le_toReal (K.finiteSharp j hj x)).mp
      (sharp_eval_le _ _ (fun i => (u.2 i).property))
  · have h := ENNReal.tendsto_nhds_zero.mp (K.continuousSharp j hj x)
      _ (ENNReal.ofReal_pos.mpr he)
    filter_upwards [h] with y hy u
    exact (ENNReal.ofReal_le_ofReal_iff he.le).mp
      ((sharp_eval_le _ _ (fun i => (u.2 i).property)).trans hy)

def UniformJets.activity {f : V → ℂ}
    (hf : UniformJets p 9 (fun _ : Unit => f)) : Activity σ hσ X where
  toFun := f
  smooth := hf.smooth ()
  finiteSharp j hj x := by
    obtain ⟨b,_,hb⟩ := (hf.tests j hj).bd x
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (iSup_le fun u => ENNReal.ofReal_le_ofReal (hb ((),u)))
  continuousSharp j hj x := by
    refine ENNReal.tendsto_nhds_zero.mpr fun ε he => ?_
    obtain ⟨δ,_,hδ,hδε⟩ := ENNReal.lt_iff_exists_real_btwn.mp he
    filter_upwards [(hf.tests j hj).cont x δ (ENNReal.ofReal_pos.mp hδ)] with y hy
    exact (iSup_le fun u => ENNReal.ofReal_le_ofReal (hy ((),u))).trans hδε.le

def Activity.mul (K L : Activity σ hσ X) : Activity σ hσ X :=
  (K.uniform.mul L.uniform).activity

def Activity.exp (K : Activity σ hσ X) : Activity σ hσ X :=
  K.uniform.singleton_exp.activity

def Activity.const (c : ℂ) : Activity σ hσ X := by
  refine UniformJets.activity ⟨fun _ => (contDiff_const (c := c)), fun j _ => ?_⟩
  cases j with
  | zero =>
    refine ⟨fun _ => ⟨‖c‖,norm_nonneg _,fun _ => ?_⟩,fun _ ε he =>
      Eventually.of_forall fun _ _ => ?_⟩
    · simp [tested]
    · simp [tested,he.le]
  | succ n =>
    refine ⟨fun _ => ⟨0,le_rfl,fun _ => ?_⟩,fun _ ε he =>
      Eventually.of_forall fun _ _ => ?_⟩
    · simp [tested,iteratedFDeriv_const_of_ne]
    · simp [tested,iteratedFDeriv_const_of_ne,he.le]

/-- A predicate for canonical formulas whose representatives will be used in the next step. -/
def Regular (f : V → ℂ) : Prop := ∃ K : Activity σ hσ X, K.toFun = f

namespace Regular
variable {f g : Field σ hσ X → ℂ} {ι : Type*}

theorem const (c : ℂ) : Regular (fun _ : V => c) := ⟨Activity.const c,rfl⟩

theorem mul (hf : Regular f) (hg : Regular g) : Regular (fun x => f x * g x) := by
  obtain ⟨K,rfl⟩ := hf
  obtain ⟨L,rfl⟩ := hg
  exact ⟨K.mul L,rfl⟩

theorem add (hf : Regular f) (hg : Regular g) : Regular (fun x => f x + g x) := by
  obtain ⟨K,rfl⟩ := hf
  obtain ⟨L,rfl⟩ := hg
  exact ⟨K.add L,rfl⟩

theorem neg (hf : Regular f) : Regular (fun x => -f x) := by
  simpa only [neg_one_mul] using (const (-1)).mul hf

theorem sub (hf : Regular f) (hg : Regular g) : Regular (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem exp (hf : Regular f) : Regular (fun x => Complex.exp (f x)) := by
  obtain ⟨K,rfl⟩ := hf
  exact ⟨K.exp,rfl⟩

theorem shift (hf : Regular f) (ζ : V) : Regular (fun x => f (ζ+x)) := by
  obtain ⟨K,rfl⟩ := hf
  exact ⟨K.shift ζ,rfl⟩

theorem prod {F : ι → V → ℂ} (s : Finset ι) (h : ∀ i ∈ s, Regular (F i)) :
    Regular (fun x => ∏ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact const _
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h _ (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem sum {F : ι → V → ℂ} (s : Finset ι) (h : ∀ i ∈ s, Regular (F i)) :
    Regular (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const _
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem pull {f : Field σ hσ Y → ℂ} (hf : Regular f) (A : V →L[ℝ] Field σ hσ Y)
    (ha : ∀ u, p u ≤ 1 → directionNorm σ hσ Y (A u) ≤ 1) : Regular (f ∘ A) := by
  obtain ⟨K,rfl⟩ := hf
  refine ⟨UniformJets.activity ⟨fun _ => K.smooth.comp A.contDiff, fun j hj => ?_⟩,rfl⟩
  let z := fun u : Unit × (Fin j → Dir p) =>
    ((),fun i => (⟨A (u.2 i).val,ha _ (u.2 i).property⟩ : Dir (directionNorm σ hσ Y)))
  have he : tested p j (fun _ : Unit => K.toFun ∘ A) =
      fun u x => tested (directionNorm σ hσ Y) j (fun _ : Unit => K.toFun) (z u) (A x) := by
    funext u x
    unfold tested
    rw [A.iteratedFDeriv_comp_right K.smooth x (by exact_mod_cast hj)]; rfl
  rw [he]
  have h := (K.uniform.tests j hj).reindex z
  exact ⟨fun x => h.bd (A x),fun x ε hε => (A.continuous.tendsto x).eventually (h.cont (A x) ε hε)⟩

end Regular
end
end ConformalPhi4.BMS
