import ConformalPhi4.Volume.SeedJet
import ConformalPhi4.Volume.SeriesLimit

/-! Concrete periodic representatives and their norm estimates before
translation by the fine-band shift. -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {a : ℕ} [NeZero a] {B : Finset Blk}
local instance (priority := high) seedNormEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _
open Polymer Extraction Ins JetN
open scoped ENNReal

def unitSeed (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (B : Finset Blk) : Sequence :=
  fun a _ X φ => unitA Adj X (siteWeight a A g m n φ) (atField (torusK A g m n a) φ)
    (project a B) X

def joinSeed (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (B : Finset Blk) (w : Sequence) : Sequence :=
  fun a _ X φ => joinAt Adj (project a B) (siteWeight a A g m n φ)
    (atField (torusK A g m n a) φ) (atField (w a) φ) X

omit [NeZero P.L] in
lemma siteLine (h : A.Critical g m) (he : P.A*ε ≤ 1) (n : ℕ) :
    UnitLine A.S.rg.h (fun i φ => siteWeight a A g m n φ i) := by
  intro i φ hp f hf
  let l := block 0 (rep i)
  let R := restrictSmooth A.S.rg.σ A.S.rg.hσ {l}
  let u := R φ
  let v := R f
  let V := potential (X := {l}) (hσ := A.S.rg.hσ) Set.univ
    (A.input g m n).g (A.input g m n).m ((A.J.D.C:E3 → ℝ) 0)
  have hV : StablePotential A.S.rg.h A.S.rg.t (D.center P.L ε) (blockRegion {l}) V := by
    unfold V
    rw [← potential_full]
    exact (A.local_est.stability {l} 0 (by simp [l,block]) (blockRegion {l})
      (region_meas _) (Set.Subset.refl _) _ _ (h.couplings he n)).1
  have ht := A.trace_bound (X := {l}) (i := 0) (by simp [l,block])
  have hd : ContDiff ℝ 9 (fun y => Complex.exp (-V y)) :=
    (ht.potential_smooth MeasurableSet.univ _ _ _).neg.cexp
  have hh : along (fun ψ => siteWeight a A g m n ψ i) φ f =
      fun t => Complex.exp (-V (u+t • v)) := by
    funext t
    have h₁ := bare_potential A.S.rg.hσ (NeZero.pos a) (hf.line hp t)
      (quartic A g m n) (massTerm A g m n) ((A.J.D.C:E3 → ℝ) 0) l
    rw [show reduce a l.pos = i from reduce_rep i,map_add,map_smul,quartic_eq,massTerm_eq] at h₁
    unfold along siteWeight; rw [← wick_eq A]; exact h₁
  dsimp only
  rw [hh]
  refine ⟨hd.comp (contDiff_const.add (contDiff_id.smul contDiff_const)),?_⟩
  have hv : directionNorm _ _ _ v ≤ A.S.rg.h :=
    directionNorm_restrict_le f (h_pos A).le (fun x hx => by
      rw [mem_singleton.mp hx]; exact hf.2 _ (by rw [show reduce a l.pos = i from reduce_rep i]; simp))
  have hj := (diagonalJet_le_activityJet _ (h_pos A) hd u v hv (n := 9) le_rfl).trans (stableJet hV _)
  have hnon : 0 ≤ quarticOn (blockRegion {l}) u :=
    sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
  have hq := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (div_nonneg A.S.pos.le (by norm_num : (0:ℝ) ≤ 4))) hnon)
  refine (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 2)).mp
    (hj.trans (ENNReal.ofReal_le_ofReal ?_))
  rw [card_singleton,pow_one]
  exact mul_le_of_le_one_right zero_le_two hq


omit [NeZero P.L] in
lemma seed_norm {K : Activities a} {k : Pol a ℝ} {b : ℝ}
    (hl : Local K) (hs : Supported K) (hr : RootBound ((P.L:ℝ)^5) k b)
    (hj : ∀ X, JetBd A.S.rg.h P.κ X (K X) (k X)) : NormBound A P.κ K b := by
  refine ⟨hl,hs,_,jetCost_supported hs A.S.rg.h P.κ,?_,fun X => (hj X).sharpen⟩
  refine hr.replace (by positivity) (fun _ => ENNReal.toReal_nonneg) (fun X => ?_) le_rfl
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hj X).cost).trans_eq
    (ENNReal.toReal_ofReal (hr.nonneg X))

lemma unit_local_seed (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (B : Finset Blk) :
    Local (unitSeed A g m n B a) := by
  apply local_of_parametric
  intro β _ u X hu
  refine Finset.measurable_sum _ fun C hC => Measurable.mul
    (Finset.measurable_prod _ fun i hi => hu.bare _ _ _ ?_)
    (Finset.measurable_prod _ fun Y hy => (torusK_local A g m n).eval ?_)
  · rw [← (mem_filter.mp hC).2]; exact mem_union_left _ (mem_sdiff.mp hi).1
  have hh := (mem_fams.mp (fat_info (mem_filter.mp hC).1).1).1 Y hy
  rintro z ⟨b,hb,hz⟩; exact hu z ⟨b,hh hb,hz⟩

lemma join_local_seed {w : Sequence} (hw : Local (w a)) (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ)
    (B : Finset Blk) : Local (joinSeed A g m n B w a) := by
  apply local_of_parametric
  intro β _ u X hu
  have hv (Y) (hy : Y ⊆ X) : Sees u Y := by
    rintro z ⟨b,hb,hz⟩; exact hu z ⟨b,hy hb,hz⟩
  refine Finset.measurable_sum _ fun Y hy => Measurable.mul ?_
    (Finset.measurable_sum _ fun C hC => Measurable.mul
      (Finset.measurable_prod _ fun i hi => hu.bare _ _ _ ?_)
      (Finset.measurable_prod _ fun Z hz => ?_))
  · split
    · exact measurable_const
    exact hw.eval (hv _ (mem_powerset.mp hy))
  · have he := (mem_filter.mp hC).2
    exact sdiff_subset (show i ∈ X \ Y by
      erw [← he]; exact mem_union_left _ (mem_sdiff.mp hi).1)
  have hs := (mem_fams.mp (fat_info (mem_filter.mp hC).1).1).1 Z hz
  by_cases h : Apart Adj Y Z
  · simp only [outside,if_pos h]; exact (torusK_local A g m n).eval (hv _ (hs.trans sdiff_subset))
  simp only [outside,if_neg h]; exact measurable_const

end
end ConformalPhi4.Volume
