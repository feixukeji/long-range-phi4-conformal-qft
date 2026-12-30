import ConformalPhi4.Volume.Geometry
import ConformalPhi4.Volume.MarkInput

/-! Rooted comparison with the infinite lattice. All lifts are pinned to one
and the same representative of the root, so the factor from the supremum in
polymerNorm is paid once and the comparison is lossless. -/
open Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Tiling Cluster BMS Flow Flow.FC Classical

variable {a L : ℕ} {X : Finset (Site a)}

def project (a : ℕ) (Y : Finset Blk) := Y.image (fun y => reduce a y.pos)

/-- An anchored lift can start at any preferred representative, not just
the nonnegative representative of the residue. -/
theorem lift_root {b : Grid} (hx : reduce a b ∈ X) (hs : X.card < a) :
    ∃ f, Lift X f ∧ Narrow X f ∧ f (reduce a b) = b := by
  obtain ⟨g,hg,hb⟩ := lift_short hs
  let u := reduce a b
  let f := fun x => g x - g u + b
  have he (x) (h : x ∈ X) : reduce a (f x) = x := by
    have ht : reduce a (f x) = reduce a (g x) - reduce a (g u) + reduce a b := by
      funext i; simp [reduce,f]
    rw [ht,hg.sectionOn x h,hg.sectionOn u hx,sub_add_cancel]
  have hn : Narrow X f := by
    intro x hx y hy i
    simp only [f,Pi.add_apply,Pi.sub_apply,add_sub_add_right_eq_sub,sub_sub_sub_cancel_right]
    exact hb _ hx _ hy i
  exact ⟨f,lift_of_narrow he hn,hn,by simp [f,u]⟩

def rooted (b : Grid) (X : Finset (Site a)) : Site a → Grid :=
  if h : reduce a b ∈ X ∧ X.card < a then (lift_root h.1 h.2).choose else rep

def lifted (i : ℕ) (b : Grid) (X : Finset (Site a)) : Finset Blk :=
  X.image (block i ∘ rooted b X)

theorem rooted_spec {b : Grid} (hx : reduce a b ∈ X) (hs : X.card < a) :
    Lift X (rooted b X) ∧ Narrow X (rooted b X) ∧ rooted b X (reduce a b) = b := by
  rw [rooted,dif_pos ⟨hx,hs⟩]
  exact (lift_root hx hs).choose_spec

theorem project_lifted {b : Grid} (hx : reduce a b ∈ X) (hs : X.card < a) (i : ℕ) :
    project a (lifted i b X) = X := by
  rw [project,lifted,image_image]
  exact (image_congr (g := id) (fun x h => (rooted_spec hx hs).1.sectionOn x h)).trans image_id

theorem lifted_card {b : Grid} (hx : reduce a b ∈ X) (hs : X.card < a) (i : ℕ) :
    (lifted i b X).card = X.card := by
  apply card_image_of_injOn
  intro x hx' y hy he
  exact (rooted_spec hx hs).1.injOn hx' hy (congrArg Blk.pos he)

def shortAt (a : ℕ) [NeZero a] (b : Grid) :=
  univ.powerset.filter (fun X : Finset (Site a) => Conn Adj X ∧ reduce a b ∈ X ∧ X.card < a)

theorem lifted_pinned [NeZero a] (hL : 1 ≤ L) (i : ℕ) (p : ℝ) (b : Grid)
    (n : Finset Blk → ℝ≥0∞) :
    (∑ X ∈ shortAt a b,
      ENNReal.ofReal (2 ^ (p * X.card) * (L:ℝ)^(5*X.card)) * n (lifted i b X)) ≤
      polymerNorm L i p n := by
  let S := shortAt a b
  let A := {Y : Finset Blk // IsPoly L i Y ∧ block i b ∈ Y}
  let w := fun Y : A => polymerWeight L p Y.val * n Y.val
  have h (X : S) := (mem_filter.mp X.property).2
  let F : S → A := fun X =>
    ⟨lifted i b X.val, (rooted_spec (h X).2.1 (h X).2.2).1.polymer (h X).1 hL i,
      mem_image.mpr ⟨reduce a b,(h X).2.1,congrArg (block i) (rooted_spec (h X).2.1 (h X).2.2).2.2⟩⟩
  have he (X : S) : project a (F X).val = X.val := project_lifted (h X).2.1 (h X).2.2 i
  have hin : Function.Injective F := by
    intro X Y hxy
    exact Subtype.ext ((he X).symm.trans ((congrArg (fun Z : A => project a Z.val) hxy).trans (he Y)))
  have hp : ∑' Y : A, w Y ≤ polymerNorm L i p n :=
    le_iSup (fun y : {y : Blk // y.lev = i} =>
      ∑' Z : {Z : Finset Blk // IsPoly L i Z ∧ y.val ∈ Z}, polymerWeight L p Z.val * n Z.val)
      ⟨block i b,rfl⟩
  have hc := (ENNReal.sum_le_tsum (f := w) (S.attach.image F)).trans hp
  rw [sum_image (fun _ _ _ _ h => hin h)] at hc
  refine le_trans (le_of_eq ?_) hc
  rw [← sum_attach]
  refine sum_congr rfl fun X _ => ?_
  change _ = polymerWeight L p (lifted i b X.val) * n (lifted i b X.val)
  rw [polymerWeight,lifted_card (h X).2.1 (h X).2.2]

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε}

theorem short_bulk [NeZero a] (e : P.A * ε ≤ 1) (hc : A.Critical g m) (k : ℕ) (b : Grid) :
    let t := D.center P.L ε
    let w := fun X : Finset (Site a) => ENNReal.ofReal ((P.L:ℝ)^(5*X.card))
    let K := fun X : Finset (Site a) => A.bulkInput g m k (lifted 0 b X)
    (∑ X ∈ shortAt a b, w X * fieldNorm A.S.rg.h P.κ (K X)) ≤
      ENNReal.ofReal (P.CL * t^(1/2:ℝ)) + ENNReal.ofReal (P.A * t^(3/4-ηB)) ∧
    (∑ X ∈ shortAt a b, w X * zeroFieldNorm A.S.rg.t (K X)) ≤
      ENNReal.ofReal (P.CL * t^2) + ENNReal.ofReal (P.A * t^(11/4-ηB)) := by
  intro t w K
  have h := hc.input_bounds e k
  have ha := lifted_pinned (a := a) P.odd.pos 0 0 b
  simp only [zero_mul,Real.rpow_zero,one_mul] at ha
  exact ⟨(ha _).trans h.1,(ha _).trans h.2⟩

end
end ConformalPhi4.Volume
