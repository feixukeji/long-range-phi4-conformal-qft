import ConformalPhi4.UV.Coupling.Wick
import ConformalPhi4.UV.Coupling.Motion

/-! 单块局部 P 及未占据块权的九阶比较，不消耗背景调节子。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Coupling
open BMS Tiling Classical
noncomputable section
set_option maxHeartbeats 950000
set_option Elab.async false
set_option maxRecDepth 6000

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
    {D : DCutoff} {O : Orbit P ε} {J : O.S.rg.Shell} {X : Finset Blk} {k n : ℕ}

variable {l : Blk} {d h c : ℝ}
local notation "U" => Space (singleton l)

def Wide (O : Orbit P ε) (C : ℝ) :=
  ∀ I : O.S.rg.Shell, ∃ a b r, Order.LocalEstimates 10 N.K₁ a b C P.A P.κ P.κ' P.c
    (1/8) r 6 P.L (by decide) ε O.S.gbar 0 I.D I.M

theorem wide (hp : ComparisonPlan P) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ O : Orbit P e, ∃ C > 0, Wide O C := by
  obtain ⟨K,_,_,C,hC,_,_,_,_,_,_,V,_,G,e,he,H⟩ := hp.base
  filter_upwards [Ioc_mem_nhdsGT he] with ε hε O
  exact ⟨C,hC,fun I => ⟨K,V,G (1/8),
    (H ε hε O.S.gbar O.S.coupling_range I.D I.M).1 _ (by norm_num)⟩⟩

def variance (O : Orbit P ε) (J : O.S.rg.Shell) (i : Bool) : ℝ :=
  if i then J.D.cov.C 0 else ctAt P.L ε J.D.cov

def cell (O : Orbit P ε) (J : O.S.rg.Shell) (k : ℕ) (i : Bool) (φ : U) :=
  cellFactor (O.x k).g (O.x k).m (variance O J i) φ

lemma cell_reg (O : Orbit P ε) (J : O.S.rg.Shell) (k : ℕ) (i : Bool) :
    Regular (cell (l := l) O J k i) :=
  ((O.trace_one l).potential_regular MeasurableSet.univ _ _ _).neg.exp

lemma stable_ten {C : ℝ} (hw : Wide O C) (I : O.S.rg.Shell) (i : Bool)
    {g m : ℂ} (hc : InCouplingRange P.A O.S.gbar (1/6) g m) (φ : U) :
    Order.fieldJet 10 O.S.rg.h (cellFactor g m (variance O I i)) φ ≤ ENNReal.ofReal 2 := by
  obtain ⟨_,_,_,H⟩ := hw I
  have he := H.stability {l} l.lev (by simp) (blockRegion {l}) (region_meas _)
    (Set.Subset.refl _) g m hc
  have hs : Order.StablePotential 10 O.S.rg.h O.S.rg.t O.S.gbar (blockRegion {l})
      (potential (X := {l}) (hσ := O.S.rg.hσ) Set.univ g m (variance O I i)) := by
    simp only [potential_full] at he
    cases i
    · rw [variance,if_neg (by decide : ¬false = true),ctAt,
        show -(2*scalingDimension ε) = -(3-ε)/2 by unfold scalingDimension; ring]
      exact he.2.1
    · exact he.1
  have hq : 0 ≤ quarticOn (blockRegion {l}) φ :=
    sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
  have hp : positiveBlocks {l} (blockRegion {l}) ≤ 1 :=
    (card_filter_le _ _).trans (card_singleton _).le
  refine (hs φ).1.trans (ENNReal.ofReal_le_ofReal ?_)
  exact (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith [O.S.pos]) hq))).trans
      ((pow_le_pow_right₀ one_le_two hp).trans_eq (pow_one _))

lemma stable_nine {C : ℝ} (hw : Wide O C) (I : O.S.rg.Shell) (i : Bool)
    {g m : ℂ} (hc : InCouplingRange P.A O.S.gbar (1/6) g m) (φ : U) :
    fieldJet O.S.rg.h (cellFactor g m (variance O I i)) φ ≤ ENNReal.ofReal 2 := by
  refine le_trans ?_ (stable_ten hw I i hc φ)
  unfold fieldJet activityJet Order.fieldJet
  exact sum_le_sum_of_subset (range_mono (by decide : 10 ≤ 10+1))

def Cells (O : Orbit P ε) (J : O.S.rg.Shell) (k : ℕ) (d : ℝ) :=
  ∀ (i : Bool) (l : Blk), ∀ φ : Space {l},
    JetPair O.S.rg.h d cellPrice φ (cell O (O.J k) k i) (cell O J k i)

theorem cells {C : ℝ} (hw : Wide O C) (he : P.A * ε < 1) (hj : ReferenceShell O D J)
    (hg : O.S.D.g = D.bump) (hd : 0 < d) (hd' : d ≤ 1/2) :
    ∀ᶠ k in atTop, Cells O J k d := by
  have hs (i : Bool) : Close (fun k => variance O (O.J k) i) (fun _ => variance O J i) := by
    cases i
    · exact ct_close hj hg
    · exact wick_close hj hg
  filter_upwards [eventually_all.mpr fun i => disks O he (hs i) hd] with k hk i l φ
  have hc := O.coupling6 he.le k
  have hp := ENNReal.ofReal_le_ofReal cellPrice_pos
  exact ⟨zero_le_two.trans cellPrice_pos,cell_reg ..,cell_reg ..,
    (stable_nine hw _ _ hc φ).trans hp,(stable_nine hw _ _ hc φ).trans hp,
    cell_gap (O.trace_one l) hd hd' O.hpos.le (hk i).1
      (fun z hz => stable_nine hw J i ((hk i).2 z hz)) φ⟩

lemma zero_reg_bound {X : Finset Blk} {f : Space X → ℂ} {a : ℝ}
    (hf : ∀ x, fieldJet h f x ≤ ENNReal.ofReal a) : fieldNorm h 0 f ≤ ENNReal.ofReal a :=
  fieldNorm_le_of_jet (fun x => by simpa [largeReg] using hf x)

def pCost (h : ℝ) := movingCost h cellPrice + cellPrice

theorem p_pair {C : ℝ} (hw : Wide O C) (he : P.A * ε ≤ 1)
    (hc : Cells O J k d) (hd : 0 ≤ d) (ζ : Sm) {Y : Finset Blk}
    (hl : l ∈ Y) (φ : U) :
    JetPair O.S.rg.h (rate O Y k d ζ) (pCost O.S.rg.h) φ
      (localP (O.x k).g (O.x k).m (O.ck k) (O.ct k) (cut {l} (linked O k ζ)))
      (localP (O.x k).g (O.x k).m (J.D.cov.C 0) (ctAt P.L ε J.D.cov) (cut {l} ζ)) := by
  have hh : 1 ≤ O.S.rg.h := (by norm_num : (1:ℝ) ≤ 30).trans O.S.width
  have ht : Order.fieldNorm 10 O.S.rg.h 0 (cell (l := l) O (O.J k) k true) ≤
      ENNReal.ofReal cellPrice := by
    refine iSup_le fun x => ?_
    simp only [largeReg,zero_mul,Real.exp_zero,ENNReal.ofReal_one,div_one]
    exact (stable_ten hw (O.J k) true (O.coupling6 he k) x).trans (ENNReal.ofReal_le_ofReal cellPrice_pos)
  have ha := shifted_pair hh (le_refl (0:ℝ)) (zero_le_two.trans cellPrice_pos) hd
    (hc true l φ).left (hc true l φ).right
    ⟨TenRegular.make (TenRegular.cell_ten (O.trace_one l) (O.x k).g (O.x k).m (O.ck k)),rfl⟩ ht
    (zero_reg_bound fun x => (hc true l x).snd) (zero_reg_bound fun x => (hc true l x).gap)
    (cut {l} (linked O k ζ)) (cut {l} ζ) φ (rate_le O k d ζ (singleton_subset_iff.mpr hl))
  simp only [largeReg,zero_mul,Real.exp_zero,mul_one] at ha
  have hr : d ≤ rate O Y k d ζ := le_add_of_nonneg_right (sum_nonneg fun _ _ => charge_pos ..)
  exact ha.sub ((hc false l φ).relax hr) (hd.trans hr)

end
end ConformalPhi4.Flow.FC.UV.Coupling
