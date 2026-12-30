import ConformalPhi4.WardIteration

/-! Complex auxiliary parameters with real Fréchet field derivatives.
Differentiability is only asserted after evaluating the finite jet on directions. -/

open Finset
namespace ConformalPhi4.BMS
open Tiling
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure EntireJet (n : ℕ) (f : ℂ → E → ℂ) : Prop where
  smooth : ∀ z, ContDiff ℝ n (f z)
  diff : ∀ j ≤ n, ∀ x v, Differentiable ℂ (fun z => iteratedFDeriv ℝ j (f z) x v)

namespace EntireJet
variable {n : ℕ} {f g : ℂ → E → ℂ}

theorem fixed {u : E → ℂ} (hu : ContDiff ℝ n u) : EntireJet n (fun _ => u) :=
  ⟨fun _ => hu,fun _ _ _ _ => differentiable_const _⟩

theorem scalar {a : ℂ → ℂ} (ha : Differentiable ℂ a) :
    EntireJet n (fun z (_ : E) => a z) := by
  refine ⟨fun _ => contDiff_const,fun j _ x v => ?_⟩
  cases j with
  | zero => simpa only [iteratedFDeriv_zero_apply] using ha
  | succ j => simp only [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]; exact differentiable_const _

theorem add (hf : EntireJet n f) (hg : EntireJet n g) :
    EntireJet n (fun z x => f z x + g z x) := by
  refine ⟨fun z => (hf.smooth z).add (hg.smooth z),fun j hj x v => ?_⟩
  have he (z) := fun_iteratedFDeriv_add_apply (x := x) (i := j)
    ((hf.smooth z).of_le (by exact_mod_cast hj)).contDiffAt
    ((hg.smooth z).of_le (by exact_mod_cast hj)).contDiffAt
  simp_rw [he,add_apply]
  exact (hf.diff j hj x v).add (hg.diff j hj x v)

theorem sub (hf : EntireJet n f) (hg : EntireJet n g) :
    EntireJet n (fun z x => f z x - g z x) := by
  refine ⟨fun z => (hf.smooth z).sub (hg.smooth z),fun j hj x v => ?_⟩
  have he (z) := iteratedFDeriv_sub_apply (x := x) (i := j)
    ((hf.smooth z).of_le (by exact_mod_cast hj)).contDiffAt
    ((hg.smooth z).of_le (by exact_mod_cast hj)).contDiffAt
  change Differentiable ℂ (fun z => iteratedFDeriv ℝ j (f z - g z) x v)
  simp_rw [he,sub_apply]
  exact (hf.diff j hj x v).sub (hg.diff j hj x v)

theorem lower (hf : EntireJet (n+1) f) : EntireJet n f :=
  ⟨fun z => (hf.smooth z).of_le (by exact_mod_cast Nat.le_succ n),
    fun j hj => hf.diff j (Nat.le_succ_of_le hj)⟩

theorem value (hf : EntireJet n f) (x : E) : Differentiable ℂ (fun z => f z x) := by
  simpa only [iteratedFDeriv_zero_apply] using hf.diff 0 (Nat.zero_le n) x Fin.elim0

def slot (f : ℂ → E → ℂ) (v : E) (z : ℂ) (x : E) := fderiv ℝ (f z) x v

private lemma slot_id (hf : ∀ z, ContDiff ℝ (n+1 : ℕ) (f z)) (v : E) (z x)
    {j : ℕ} (hj : j ≤ n) (m : Fin j → E) :
    iteratedFDeriv ℝ j (slot f v z) x m =
      iteratedFDeriv ℝ (j+1) (f z) x (Fin.snoc (α := fun _ => E) m v) := by
  let T := ContinuousLinearMap.apply ℝ ℂ v
  change iteratedFDeriv ℝ j (T ∘ fderiv ℝ (f z)) x m = _
  have hd : ContDiff ℝ n (fderiv ℝ (f z)) := (hf z).fderiv_right (by simp)
  rw [T.iteratedFDeriv_comp_left hd.contDiffAt (by exact_mod_cast hj),
    iteratedFDeriv_succ_apply_right,Fin.init_snoc,Fin.snoc_last]
  rfl

theorem derivative (hf : EntireJet (n+1) f) (v : E) : EntireJet n (slot f v) := by
  refine ⟨fun z => ((hf.smooth z).fderiv_right
    (by simp : (n:WithTop ℕ∞)+1 ≤ _)).clm_apply contDiff_const,fun j hj x m => ?_⟩
  simp_rw [fun z => slot_id hf.smooth v z x hj m]
  exact hf.diff _ (Nat.succ_le_succ hj) _ _

theorem succ (hs : ∀ z, ContDiff ℝ (n+1 : ℕ) (f z))
    (hv : ∀ x, Differentiable ℂ (fun z => f z x))
    (hd : ∀ v, EntireJet n (slot f v)) : EntireJet (n+1) f := by
  refine ⟨hs,fun j hj x m => ?_⟩
  cases j with
  | zero => simp only [iteratedFDeriv_zero_apply]; exact hv _
  | succ j =>
    have h := (hd (m (Fin.last j))).diff j (Nat.le_of_succ_le_succ hj) x (Fin.init m)
    simp_rw [fun z => slot_id hs (m (Fin.last j)) z x (Nat.le_of_succ_le_succ hj) (Fin.init m),
      Fin.snoc_init_self] at h
    exact h

theorem mul (hf : EntireJet n f) (hg : EntireJet n g) :
    EntireJet n (fun z x => f z x * g z x) := by
  induction n generalizing f g with
  | zero =>
    refine ⟨fun z => (hf.smooth z).mul (hg.smooth z),fun j hj x _ => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hj
    simp only [iteratedFDeriv_zero_apply]
    exact (hf.value x).mul (hg.value x)
  | succ n ih =>
    refine succ (fun z => (hf.smooth z).mul (hg.smooth z))
      (fun x => (hf.value x).mul (hg.value x)) (fun v => ?_)
    have he : slot (fun z x => f z x * g z x) v =
        fun z x => f z x * slot g v z x + slot f v z x * g z x := by
      funext z x
      change fderiv ℝ (f z * g z) x v = _
      rw [fderiv_mul ((hf.smooth z).differentiable (by simp) x)
        ((hg.smooth z).differentiable (by simp) x)]
      change f z x * slot g v z x + g z x * slot f v z x = _
      rw [mul_comm (g z x)]
    rw [he]
    exact (ih hf.lower (hg.derivative v)).add (ih (hf.derivative v) hg.lower)

theorem exp (hf : EntireJet n f) : EntireJet n (fun z x => Complex.exp (f z x)) := by
  induction n with
  | zero =>
    refine ⟨fun z => (hf.smooth z).cexp,fun j hj x _ => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hj
    simp only [iteratedFDeriv_zero_apply]; exact (hf.value x).cexp
  | succ n ih =>
    refine succ (fun z => (hf.smooth z).cexp) (fun x => (hf.value x).cexp) fun v => ?_
    have he : slot (fun z x => Complex.exp (f z x)) v =
        fun z x => Complex.exp (f z x) * slot f v z x := by
      funext z x
      unfold slot
      rw [((hf.smooth z).differentiable (by simp) x).hasFDerivAt.cexp.fderiv]
      rfl
    rw [he]; exact (ih hf.lower).mul (hf.derivative v)

theorem pull (hf : EntireJet n f) (T : F →L[ℝ] E) : EntireJet n (fun z => f z ∘ T) := by
  refine ⟨fun z => (hf.smooth z).comp T.contDiff,fun j hj x v => ?_⟩
  simp_rw [fun z => T.iteratedFDeriv_comp_right (hf.smooth z) x (by exact_mod_cast hj : (j:WithTop ℕ∞) ≤ _),
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  exact hf.diff _ hj _ _

theorem sum {ι : Type*} (s : Finset ι) {u : ι → ℂ → E → ℂ}
    (h : ∀ i ∈ s, EntireJet n (u i)) : EntireJet n (fun z x => ∑ i ∈ s, u i z x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact fixed contDiff_const
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

theorem prod {ι : Type*} (s : Finset ι) {u : ι → ℂ → E → ℂ}
    (h : ∀ i ∈ s, EntireJet n (u i)) : EntireJet n (fun z x => ∏ i ∈ s, u i z x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact fixed contDiff_const
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h _ (mem_insert_of_mem hj))

end EntireJet

theorem Regular.fixed {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Tiling.Blk} {f : Field σ hσ X → ℂ}
    (hf : Regular f) : EntireJet 9 (fun _ => f) := by
  obtain ⟨K,rfl⟩ := hf
  exact EntireJet.fixed K.smooth

theorem jetLine_of_entire {σ L i : ℕ} {hσ : 2 ≤ σ} {R : ℂ → RemainderData σ hσ}
    (h : ∀ X, IsPoly L i X → EntireJet 9 (fun z => R z X)) (d : ℝ) : JetLine L i d R :=
  ⟨fun X hx => (h X hx).smooth _,fun X hx => (h X hx).smooth _,
    fun X hx x j hj v => ((h X hx).diff j hj x v).differentiableOn⟩

end
end ConformalPhi4.BMS
