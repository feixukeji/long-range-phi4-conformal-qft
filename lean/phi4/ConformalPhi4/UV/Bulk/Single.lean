import ConformalPhi4.UV.Bulk.Extract

/-! 抽取的局部条件。只比较一个块上保留任意部分抽取的指数，以及真空常数。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Bulk
open BMS Tiling Classical Extraction Polymer Coupling
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
set_option Elab.async false

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
    {D : DCutoff} {O : Orbit P ε} {J : O.S.rg.Shell} {X : Finset Blk} {k n : ℕ}

variable {Z : Finset Blk} {l : Blk} {A B : Coupling.Family} {d b a : ℝ}

def vac (O : Orbit P ε) (I : O.S.rg.Shell) (k : ℕ) (l : Blk) :=
  Complex.exp (-(∑ W ∈ Flow.sm P.L l, stepF₀ P.L ε I.D.cov I.M.P (O.x k) W l))

def part (O : Orbit P ε) (I : O.S.rg.Shell) (k : ℕ) (T : Sets) (φ : Space {l}) :=
  Complex.exp (-coarsePotential P.L ε I.D.cov (O.x k).g (O.x k).m φ +
    ∑ W ∈ T, (stepF₀ P.L ε I.D.cov I.M.P (O.x k) W l + stepF₁ P.L ε I.D.cov I.M.P (O.x k) W l φ))

def OneBlock (O : Orbit P ε) (J : O.S.rg.Shell) (k : ℕ) (d b : ℝ) :=
  ∀ l : Blk, l.lev = 1 → ∀ T ⊆ Flow.sm P.L l, ∀ φ : Space {l},
    JetPair O.S.rg.h d (b * largeReg P.κ φ) φ (part O (O.J k) k T) (part O J k T)

def Vacuum (O : Orbit P ε) (J : O.S.rg.Shell) (k : ℕ) (d b : ℝ) :=
  ∀ l : Blk, l.lev = 1 → ‖vac O (O.J k) k l‖ ≤ b ∧ ‖vac O J k l‖ ≤ b ∧
    ‖vac O (O.J k) k l - vac O J k l‖ ≤ b*d

def exponents (O : Orbit P ε) (I : O.S.rg.Shell) (k : ℕ) (φ : Space Z) (W : Finset Blk) (l : Blk) :=
  if hl : l ∈ Z then stepF₀ P.L ε I.D.cov I.M.P (O.x k) W l +
    stepF₁ P.L ε I.D.cov I.M.P (O.x k) W l (restrictField (singleton_subset_iff.mpr hl) φ)
  else 0

def data (O : Orbit P ε) (I : O.S.rg.Shell) (k : ℕ) (A : Coupling.Family) (Z : Finset Blk) :
    Table Z where
  w φ l := if hl : l ∈ Z then Complex.exp (-coarsePotential P.L ε I.D.cov (O.x k).g (O.x k).m
      (restrictField (singleton_subset_iff.mpr hl) φ)) else 1
  f φ W l := Complex.exp (exponents O I k φ W l)
  fi φ W l := Complex.exp (-exponents O I k φ W l)
  inv φ W l := by rw [← Complex.exp_add,add_neg_cancel,Complex.exp_zero]
  K φ X := readSub A X φ

lemma output_eq (h : Before O J k A) (hz : IsPoly P.L 1 Z) :
    output O J k Z = fun φ =>
      (∏ l ∈ Z, vac O J k l) * full P.L (data O J k A Z) φ := by
  funext φ
  rw [h.2]
  unfold extractBackground extractionFor
  erw [if_pos hz]
  unfold extractStep
  conv_rhs => lhs; simp only [vac,Complex.exp_neg,prod_inv_distrib]
  rfl

lemma part_eq (O : Orbit P ε) (I : O.S.rg.Shell) (k : ℕ) (A : Coupling.Family)
    (T : Sets) (hl : l ∈ Z) :
    (fun φ : Space Z => newW ((data O I k A Z).w φ) ((data O I k A Z).f φ) T l) =
      fun φ => part O I k (T.filter fun W => l ∈ W) (restrictField (singleton_subset_iff.mpr hl) φ) := by
  funext φ
  simp only [newW,data,dif_pos hl,exponents,part,Complex.exp_add,Complex.exp_sum]
  rfl

theorem OneBlock.stable (h : OneBlock O J k d b) (hz : IsPoly P.L 1 Z) (A B : Coupling.Family)
    (φ : Space Z) : StablePairs O.S.rg.h d b P.κ φ (SmA P.L (nb Z))
      (data O (O.J k) k A Z) (data O J k B Z) := by
  intro T ht l hl
  have hs : T.filter (fun W => l ∈ W) ⊆ Flow.sm P.L l := by
    intro W hw
    obtain ⟨hm,hi⟩ := mem_filter.mp hw
    obtain ⟨hy,hc,hn⟩ := mem_SmA.mp (ht hm)
    refine (mem_sm_iff P.odd.pos).mpr ⟨⟨hc,?_⟩,hn,hi⟩
    intro x hx
    exact (nb_lev hz.2 _ (hy hx)).trans (hz.2 l hl).symm
  let i := singleton_subset_iff.mpr hl
  have he := JetPair.restrict i φ (h l (hz.2 l hl) _ hs (restrictField i φ))
  rw [reg_restrict,prod_singleton] at he
  rw [part_eq O _ _ A _ hl,part_eq O _ _ B _ hl]
  exact he

theorem source (hA : Before O (O.J k) k A) (hB : Before O J k B)
    (hd : 0 ≤ d) (ha : 0 ≤ a) (hn : Z.card ≤ n)
    (hs : ∀ X, IsPoly P.L 1 X → X.card ≤ n →
      ∀ φ : Space X, JetPair O.S.rg.h d (a * largeReg P.κ φ) φ (A X) (B X))
    (φ : Space Z) :
    SourcePairs O.S.rg.h d a P.κ φ (data O (O.J k) k A Z) (data O J k B Z) := by
  intro Y hy
  simp only [data,readSub,dif_pos hy]
  by_cases hx : IsPoly P.L 1 Y
  · have he := JetPair.restrict hy φ (hs Y hx ((card_le_card hy).trans hn) _)
    rw [reg_restrict] at he
    exact he
  have h₁ : (A Y).toFun = fun _ => 0 := funext (hA.1 Y hx)
  have h₂ : (B Y).toFun = fun _ => 0 := funext (hB.1 Y hx)
  rw [h₁,h₂]
  exact JetPair.zero (mul_nonneg ha (weightOn_nn P.κp.le _ _)) hd _

lemma Vacuum.prod (h : Vacuum O J k d b) (hz : IsPoly P.L 1 Z)
    (hn : Z.card ≤ n) (hd : 0 ≤ d) (hb : 0 ≤ b) (φ : Space Z) :
    JetPair O.S.rg.h d (times n b) φ (fun _ => ∏ l ∈ Z, vac O (O.J k) k l)
      (fun _ => ∏ l ∈ Z, vac O J k l) := by
  refine JetPair.prod_const Z hn hb O.hpos.le hd (F := fun l _ => vac O (O.J k) k l)
    (G := fun l _ => vac O J k l) fun l hl => ?_
  obtain ⟨ha,hb',hc⟩ := h l (hz.2 l hl)
  exact ⟨hb,.const _,.const _,(fieldJet_const_le ..).trans (ENNReal.ofReal_le_ofReal ha),
    (fieldJet_const_le ..).trans (ENNReal.ofReal_le_ofReal hb'),
    (fieldJet_const_le φ O.S.rg.h (_ - _)).trans (ENNReal.ofReal_le_ofReal hc)⟩

def SingleComparison (O : Orbit P ε) (J : O.S.rg.Shell) :=
  ∃ b ≥ (0:ℝ), ∀ d > (0:ℝ), ∀ᶠ k in atTop, OneBlock O J k d b

def VacuumComparison (O : Orbit P ε) (J : O.S.rg.Shell) :=
  ∃ b ≥ (0:ℝ), ∀ d > (0:ℝ), ∀ᶠ k in atTop, Vacuum O J k d b

theorem output_small (h : BlockedComparison O J) (hs : SingleComparison O J)
    (hv : VacuumComparison O J) :
    SmallEach P.L (fun k Z => fieldNorm O.S.rg.h P.κ
      (output O (O.J k) k Z - output O J k Z)) := by
  intro n δ hδ
  obtain ⟨a,ha,H⟩ := h n
  obtain ⟨b,hb,E⟩ := hs
  obtain ⟨v,hv',W⟩ := hv
  let c := 2 * (times n v * extCost n a b)
  have hc : 0 ≤ c := mul_nonneg zero_le_two (mul_nonneg (zero_le_one.trans (times_one ..))
    (mul_nonneg (Nat.cast_nonneg _) (pieceCost_nn ..)))
  let d := δ/(c+1)
  have hd : 0 < d := div_pos hδ (by positivity)
  filter_upwards [H d hd,E d hd,W d hd] with k hk he hw Z hz hn
  obtain ⟨A,B,hA,hB,hk'⟩ := hk
  rw [output_eq hA hz,output_eq hB hz]
  have hg : c*d ≤ δ := by
    rw [show d = δ/(c+1) from rfl,← mul_div_assoc,div_le_iff₀ (by positivity : 0 < c+1)]
    nlinarith
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hg)
  apply JetPair.norm hc hd.le
  intro φ
  have hu := full_pair P.odd.pos (he.stable hz A B φ) (source hA hB hd.le ha hn hk' φ)
    O.hpos.le hd.le hb ha P.κp.le hn
  unfold c
  rw [mul_assoc,mul_assoc]
  exact (hw.prod hz hn hd.le hv' φ).mul hu O.hpos.le hd.le

end
end ConformalPhi4.Flow.FC.UV.Bulk
