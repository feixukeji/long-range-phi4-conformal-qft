import ConformalPhi4.UV.Coupling.Factors

/-! 每个 B9 相容族的比较，包括联合涨落积分。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Coupling
open BMS Tiling Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open Polymer Reblock
set_option Elab.async false
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
    {D : DCutoff} {O : Orbit P ε} {J : O.S.rg.Shell} {X : Finset Blk} {k n : ℕ}

variable {C d : ℝ} {Y : Finset Blk} {K H : Family}
local notation "V" => Space Y

abbrev Group := Finset (Finset Blk ⊕ Blk)

def integrand (O : Orbit P ε) (J : O.S.rg.Shell) (k : ℕ) (K : Family) (S : Group) (z x : V) :=
  (∏ X ∈ S.toLeft, readSub K X (z+x)) * ∏ l ∈ S.toRight, pBlock O J k l z x

lemma prod_diff {ι : Type} {F : ι → V × V → ℂ} (s : Finset ι)
    (h : ∀ i ∈ s, ContDiff ℝ 9 (F i)) : ContDiff ℝ 9 (fun x => ∏ i ∈ s, F i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact contDiff_const
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h _ (mem_insert_of_mem hj))

lemma smooth_of_reg {f : V → ℂ} (hf : Regular f) : ContDiff ℝ 9 f := by
  obtain ⟨A,rfl⟩ := hf; exact A.smooth

lemma integrand_diff (O : Orbit P ε) (J : O.S.rg.Shell) (k : ℕ) (K : Family) {S : Group}
    (hu : occ S ⊆ Y) :
    ContDiff ℝ 9 (Function.uncurry (integrand (Y := Y) O J k K S)) := by
  have h₁ (X) : ContDiff ℝ 9 (fun x : V × V => readSub K X (x.1+x.2)) :=
    (smooth_of_reg (readSub_regular K X Y)).comp (contDiff_fst.add contDiff_snd)
  have h₂ (l) (hl : l ∈ S.toRight) : ContDiff ℝ 9 (fun x : V × V => pBlock O J k l x.1 x.2) := by
    have hm : l ∈ Y := hu (mem_union_right _ hl)
    exact ((smooth_of_reg (block_reg O J k true hm)).comp (contDiff_fst.add contDiff_snd)).sub
      ((smooth_of_reg (block_reg O J k false hm)).comp contDiff_snd)
  exact (prod_diff S.toLeft (F := fun X (x : V × V) => readSub K X (x.1+x.2))
    (fun X _ => h₁ X)).mul (prod_diff S.toRight (F := fun l (x : V × V) =>
      pBlock O J k l x.1 x.2) h₂)

def productCost (O : Orbit P ε) (n : ℕ) (C : ℝ) :=
  2 * (times (2^n) (inputCost O C) * times n (pCost O.S.rg.h))

lemma productCost_nn (O : Orbit P ε) (n : ℕ) (C : ℝ) : 0 ≤ productCost O n C :=
  mul_nonneg zero_le_two (mul_nonneg (zero_le_one.trans (times_one ..))
    (zero_le_one.trans (times_one ..)))

structure Ready (O : Orbit P ε) (J : O.S.rg.Shell) (k : ℕ) (C d : ℝ) (K H : Family) : Prop where
  wide : Wide O C
  small : P.A * ε ≤ 1
  ten : O.Ten
  b₁ : Bulk.bounded O (O.J k)
  b₂ : Bulk.bounded O J
  repr₁ : (fun X => (K X).toFun) = Bulk.input O (O.J k) k
  repr₂ : (fun X => (H X).toFun) = Bulk.input O J k
  gap : QGap O J k d
  cells : Cells O J k d
  pos : 0 ≤ d

variable {S : Group}

theorem Ready.sample (h : Ready O J k C d K H) (hn : Y.card ≤ n)
    (hu : occ S ⊆ Y) (ho : Ok (Tch P.L) S) (ζ : Sm) (φ : V) :
    JetPair O.S.rg.h (rate O Y k d ζ)
      (productCost O n C * (largeReg P.κ (cut Y (linked O k ζ) + φ) * largeReg P.κ (cut Y ζ + φ))) φ
      (integrand O (O.J k) k K S (cut Y (linked O k ζ))) (integrand O J k H S (cut Y ζ)) := by
  have hr := rate_nn O Y k h.pos ζ
  have hd : (↑S.toLeft : Set (Finset Blk)).PairwiseDisjoint id := by
    intro X hx W hw hne
    exact disjoint_left.mpr fun l hl hl' => ho.1 X hx W hw hne l hl l hl' (tch_refl P.odd.pos l)
  have hs : U S.toLeft ⊆ Y := Subset.trans subset_union_left hu
  have hy (X) (hx : X ∈ S.toLeft) : X ⊆ Y := fun _ hm => hs (mem_U.mpr ⟨X,hx,hm⟩)
  have hl : S.toRight ⊆ Y := Subset.trans subset_union_right hu
  have hc : S.toLeft.card ≤ 2^n := by
    have ha : S.toLeft ⊆ Y.powerset := fun X hx => mem_powerset.mpr (hy X hx)
    exact (card_le_card ha).trans (by rw [card_powerset]; exact Nat.pow_le_pow_right (by decide) hn)
  have hk := JetPair.disjoint S.toLeft hc hd hs (cut Y (linked O k ζ)+φ) (cut Y ζ+φ)
    P.κp.le (inputCost_nn O C) O.hpos.le hr
    (F := fun X y => readSub K X (cut Y (linked O k ζ)+y))
    (G := fun X y => readSub H X (cut Y ζ+y))
    (fun X hx => sub_pair h.wide h.small h.ten h.b₁ h.b₂ h.repr₁ h.repr₂ h.gap h.pos ζ (hy X hx) φ)
  have hp := JetPair.prod_const S.toRight ((card_le_card hl).trans hn)
    (pCost_nn O) O.hpos.le hr
    (F := fun l => pBlock O (O.J k) k l (cut Y (linked O k ζ)))
    (G := fun l => pBlock O J k l (cut Y ζ))
    (fun l hm => pBlock_pair h.wide h.small h.cells h.pos ζ (hl hm) φ)
  unfold productCost
  rw [mul_assoc (2:ℝ),mul_right_comm _ (times n _)]
  exact hk.mul hp O.hpos.le hr

def groupMean (O : Orbit P ε) (J : O.S.rg.Shell) (k : ℕ) (K : Family) (S : Group) (φ : V) :=
  ∫ ζ, integrand O J k K S (cut Y ζ) φ ∂J.M.P

theorem Ready.mean (h : Ready O J k C d K H) (hb : Higher O)
    (hj : ReferenceShell O D J) (hg : O.S.D.g = D.bump)
    (hk : k ≠ 0) (hy : ∀ x ∈ Y, x.lev = 0) (hn : Y.card ≤ n)
    (hu : occ S ⊆ Y) (ho : Ok (Tch P.L) S) (φ : V) :
    JetPair O.S.rg.h (d + defectBound O J n k)
      (jointCost n (productCost O n C) * largeReg (4*P.κ) φ) φ
      (groupMean O (O.J k) k K S) (groupMean O J k H S) :=
  joint_average hb hj hg hk hy hn (integrand_diff O (O.J k) k K hu) (integrand_diff O J k H hu)
    (productCost_nn ..) h.pos (h.sample hn hu ho) φ


end
end ConformalPhi4.Flow.FC.UV.Coupling

