import ConformalPhi4.UV.Prefix.Lifts

/-! 同一周期算子在有限前缀上的估计。不假设此后仍处于临界盒。 -/
namespace ConformalPhi4.Volume
noncomputable section
open Flow.FC.UV (Through)
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

/- Volume/LocalJet 的有限前缀形式。 -/
section
open MeasureTheory Finset
open scoped ENNReal
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling JetN Classical
variable {a L : ℕ} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε}
  {X : Finset (Site a)} {φ f ζ : Sm} {h : ℝ}
variable [NeZero a] [NeZero L] [NeZero P.L]
omit [NeZero P.L] in

lemma p_jet_through {n : ℕ} (h : Through A g m n) (hp : φ ∈ periodicSet a) (hf : Direction A.S.rg.h X f)
    (hz : ζ ∈ periodicSet (↑(a*P.L):ℝ)) {x : Site (a*P.L)} (hx : parent a P.L x ∈ X) :
    let H := fun t : ℝ => (actual a A g m n (φ+t • f)).p x ζ
    ContDiff ℝ 9 H ∧ Jn 9 H 0 ≤
      pCost A * Mode.joint.reg 6 P.κ (alpha A) (down P.L ε φ) ζ (lower P.L rep x) := by
  intro H
  let l := lower P.L rep x
  let R := restrictSmooth A.S.rg.σ A.S.rg.hσ {l}
  let q := R ζ
  let u := R (down P.L ε φ)
  let v := R (down P.L ε f)
  let K := localP (l := l) (hσ := A.S.rg.hσ) (A.input g m n).g (A.input g m n).m
    (A.J.D.cov.C 0) (ctAt P.L ε A.J.D.cov)
  have he : H = fun t => K q (u + t • v) := by
    funext t
    unfold H
    rw [single_copy A g m n (hf.line hp t) hz]
    unfold fineP ordinaryP K
    rw [quartic_eq,massTerm_eq,ctAt,wick_next,wick_eq,down_line,map_add,map_smul]
  rw [he]
  have ht := A.trace_bound (X := {l}) (i := 0) (by simp [l,lower,block])
  obtain ⟨B,hB⟩ := ht.localP_regular (A.input g m n).g (A.input g m n).m
    (A.J.D.cov.C 0) (ctAt P.L ε A.J.D.cov) q
  change B.toFun = K q at hB
  have hd : ContDiff ℝ 9 (K q) := hB ▸ B.smooth
  refine ⟨hd.comp (contDiff_const.add (contDiff_id.smul contDiff_const)),?_⟩
  have hn : jointNorm A.S.rg.h P.κ (alpha A) K ≤ ENNReal.ofReal (pCost A) := by
    unfold K ctAt
    rw [show -(2*scalingDimension ε) = -(3-ε)/2 by unfold scalingDimension; ring]
    exact (A.local_est.pBound l _ _ (1/64) (by norm_num) (by norm_num) (h.adm).couplings).1
  have hq : fieldJet A.S.rg.h (K q) u / ENNReal.ofReal (jointReg P.κ (alpha A) q u) ≤
      ENNReal.ofReal (pCost A) :=
    (le_iSup_of_le q (le_iSup_of_le u le_rfl) : _ ≤ jointNorm A.S.rg.h P.κ (alpha A) K).trans hn
  have hr : jointReg P.κ (alpha A) q u =
      Mode.joint.reg 6 P.κ (alpha A) (down P.L ε φ) ζ l := by
    unfold q u R
    rw [jointReg,← map_add,largeReg_restrictSmooth,largeReg_restrictSmooth,fluct_prod]
    simp only [prod_singleton]; rfl
  rw [hr] at hq
  have h₁ := diagonalJet_le_activityJet _ (h_pos A) hd u v (down_direction A hf hx) (n := 9) le_rfl
  have h₂ := h₁.trans ((ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (Mode.reg_pos ..)).ne'
    ENNReal.ofReal_ne_top).mp hq)
  rw [← ENNReal.ofReal_mul (pCost_pos A).le] at h₂
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pCost_pos A).le (Mode.reg_pos ..).le)).mp h₂
omit [NeZero P.L] in

lemma v_jet_through {n : ℕ} (h : Through A g m n) (he : P.A * ε ≤ 1)
    (hp : φ ∈ periodicSet a) (hf : Direction A.S.rg.h X f)
    {x : Site (a*P.L)} (hx : parent a P.L x ∈ X) :
    let H := fun t : ℝ => (actual a A g m n (φ+t • f)).v x
    ContDiff ℝ 9 H ∧ Jn 9 H 0 ≤ 2 := by
  intro H
  have : NeZero P.L := ⟨P.odd.pos.ne'⟩
  let l := lower P.L rep x
  let R := restrictSmooth A.S.rg.σ A.S.rg.hσ {l}
  let u := R (down P.L ε φ)
  let v := R (down P.L ε f)
  let V := potential (X := {l}) (hσ := A.S.rg.hσ) Set.univ
    (A.input g m n).g (A.input g m n).m (ctAt P.L ε A.J.D.cov)
  have hV : StablePotential A.S.rg.h A.S.rg.t (D.center P.L ε) (blockRegion {l}) V := by
    unfold V ctAt
    rw [show -(2*scalingDimension ε) = -(3-ε)/2 by unfold scalingDimension; ring,← potential_full]
    exact (A.local_est.stability {l} 0 (by simp [l,lower,block]) (blockRegion {l})
      (region_meas _) (Set.Subset.refl _) _ _ (h.couplings he)).2.1
  have ht := A.trace_bound (X := {l}) (i := 0) (by simp [l,lower,block])
  have hd : ContDiff ℝ 9 (fun y => Complex.exp (-V y)) :=
    (ht.potential_smooth MeasurableSet.univ _ _ _).neg.cexp
  have hh : H = fun t => Complex.exp (-V (u+t • v)) := by
    funext t
    have hh := actual_blockV A g m n (hf.line hp t) l
    rw [Slice.blockV,show residue (a*P.L) l = x from residue_lower reduce_rep x,
      down_line,map_add,map_smul] at hh
    exact hh
  rw [hh]
  refine ⟨hd.comp (contDiff_const.add (contDiff_id.smul contDiff_const)),?_⟩
  have hj := (diagonalJet_le_activityJet _ (h_pos A) hd u v
    (down_direction A hf hx) (n := 9) le_rfl).trans (stableJet hV _)
  have hnon : 0 ≤ quarticOn (blockRegion {l}) u :=
    sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
  have hq := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (div_nonneg A.S.pos.le (by norm_num : (0:ℝ) ≤ 4))) hnon)
  refine (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 2)).mp
    (hj.trans (ENNReal.ofReal_le_ofReal ?_))
  rw [card_singleton,pow_one]
  exact mul_le_of_le_one_right zero_le_two hq

end

/- Volume/JetProduct 的有限前缀形式。 -/
section
open MeasureTheory Finset Filter
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS JetN Cluster Polymer Extraction Reblock Classical
local instance (priority := high) jetProdEqThrough (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _
variable {a : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {γ : Measure Sm}
  {X : Finset (Site a)} {K : Activities (a*P.L)} {k : Pol (a*P.L) ℝ}

theorem factors_jet_through {n : ℕ} (h : Through A g m n) (hk : ∀ Y, JetBd A.S.rg.h P.κ Y (K Y) (k Y))
    (hn : ∀ Y, 0 ≤ k Y) {C : Finset (Finset (Site (a*P.L)) ⊕ Site (a*P.L))}
    (ho : Ok Adj C) (hc : occ C ⊆ children P.L X)
    (φ : Sm) (hp : φ ∈ periodicSet a) (f : Sm) (hf : Direction A.S.rg.h X f)
    (ζ : Sm) (hz : ζ ∈ periodicSet (↑(a*P.L):ℝ)) :
    let H := fun t : ℝ => factors A g m n K C (φ+t • f) ζ
    ContDiff ℝ 9 H ∧ Jn 9 H 0 ≤
      ((∏ Y ∈ C.toLeft, k Y) * pCost A ^ C.toRight.card) * wholeReg A X φ ζ := by
  intro H
  let B := fun Y (t : ℝ) => inNoise (L := P.L) ε (φ+t • f) K Y ζ
  let G := fun i (t : ℝ) => (actual a A g m n (φ+t • f)).p i ζ
  let ψ := down P.L ε φ
  have hB (Y) (hY : Y ∈ C.toLeft) := shifted_jet A hp hf hz hk hn
    (Y := Y) (fun _ hi => hc (mem_union_left _ (mem_U.mpr ⟨_,hY,hi⟩)))
  have hG (i) (hi : i ∈ C.toRight) := p_jet_through h hp hf hz
    (x := i) (mem_child_chart.mp (hc (mem_union_right _ hi)))
  have h₁ : ∀ Y ∈ C.toLeft, ContDiff ℝ 9 (B Y) := fun _ hY => (hB _ hY).1
  have h₂ : ∀ i ∈ C.toRight, ContDiff ℝ 9 (G i) := fun _ hi => (hG _ hi).1
  have h₃ : Jn 9 (fun t => ∏ Y ∈ C.toLeft, B Y t) 0 ≤
      (∏ Y ∈ C.toLeft, k Y) * jr A (U C.toLeft) ψ ζ := by
    rw [family_jr A ho.1,← prod_mul_distrib]
    exact (Jn_prod_le _ h₁ 0).trans (prod_le_prod (fun _ _ => Jn_nonneg ..) (fun _ hy => (hB _ hy).2))
  have h₄ : Jn 9 (fun t => ∏ i ∈ C.toRight, G i t) 0 ≤
      pCost A ^ C.toRight.card * jr A C.toRight ψ ζ := by
    rw [jr,← prod_const,← prod_mul_distrib]
    exact (Jn_prod_le _ h₂ 0).trans (prod_le_prod (fun _ _ => Jn_nonneg ..) (fun _ hi => (hG _ hi).2))
  have hs := contDiff_prod h₁
  have ht := contDiff_prod h₂
  refine ⟨hs.mul ht,(Jn_mul_le hs ht 0).trans ((mul_le_mul h₃ h₄ (Jn_nonneg ..)
    ((Jn_nonneg ..).trans h₃)).trans ?_)⟩
  rw [mul_mul_mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (prod_nonneg fun _ _ => hn _)
    (pow_nonneg (pCost_pos A).le _))
  have he : jr A (occ C) ψ ζ = jr A (U C.toLeft) ψ ζ * jr A C.toRight ψ ζ := by
    unfold jr occ
    convert prod_union (f := fun x => Mode.joint.reg 6 P.κ (alpha A) ψ ζ (lower P.L rep x)) ho.2.symm using 1
    congr!
  rw [← he]
  exact jr_mono A hc ψ ζ

end

/- Volume/StepJets 的有限前缀形式。 -/
section
open MeasureTheory Finset
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS JetN Cluster Polymer ActBound Extraction Reblock Classical
attribute [local irreducible] Dg
local instance (priority := high) sjEqThrough (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _
variable {a L : ℕ} [NeZero a] [NeZero L]
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {γ : Measure Sm}
  {K : Activities (a*P.L)} {k : Pol (a*P.L) ℝ}
omit [NeZero P.L] in

theorem v_product_through {n : ℕ} (h : Through A g m n) (he : P.A*ε ≤ 1)
    {X : Finset (Site a)} {φ f : Sm} (hp : φ ∈ periodicSet a) (hf : Direction A.S.rg.h X f)
    (I : Finset (Site (a*P.L))) (hi : ∀ x ∈ I, parent a P.L x ∈ X) :
    let F := fun t : ℝ => Extraction.wt (actual a A g m n (φ+t • f)).v I
    ContDiff ℝ 9 F ∧ Jn 9 F 0 ≤ 2^I.card := by
  have hh (x) (hx : x ∈ I) := v_jet_through h he hp hf (hi x hx)
  let v := fun x (t : ℝ) => (actual a A g m n (φ+t • f)).v x
  have hv : ∀ x ∈ I, ContDiff ℝ 9 (v x) := fun x hx => (hh x hx).1
  refine ⟨contDiff_prod hv,(Jn_prod_le I hv 0).trans ?_⟩
  rw [← prod_const]
  exact prod_le_prod (fun _ _ => Jn_nonneg ..) (fun x hx => (hh x hx).2)
variable (ha : 29 ≤ a) {n : ℕ} (h : Through A g m n) (he : P.A * ε ≤ 1)
    (law : ShellLaw D (scalingDimension ε) a P.L γ)
    (H : Strong A (27*P.κ) (27*P.κ'))
    (hm : Local K) (hk : ∀ Y, JetBd A.S.rg.h P.κ Y (K Y) (k Y)) (hn : ∀ Y, 0 ≤ k Y)
include ha h he law H hm hk hn

theorem integrated_jet_through (X : Finset (Site a)) :
    JetBd A.S.rg.h P.κ X (fun φ => (actual a A g m n φ).integrated γ
      (inNoise (L := P.L) ε φ K) X) (fluctCost a P.L (fibreLoss P.L) (pCost A) k X) := by
  unfold Slice.integrated 𝒮 fluctCost
  let v := fun φ => (actual a A g m n φ).v
  let p := fun φ => (actual a A g m n φ).p
  let E := fun u : Sm → ℂ => ∫ ζ, u ζ ∂γ
  refine JetBd.act (G := fun φ => wgt (parent a P.L) Adj univ E (v φ)
    (inNoise (L := P.L) ε φ K) (p φ)) (fun C _ hC _ => if_neg hC) ?_ X
  intro C _ ho _
  let Z := supp (cl (parent a P.L)) C
  have hc : occ C ⊆ children P.L Z := fun _ hx => mem_child_chart.mpr (mem_supp_cl hx)
  have ha' := jet_average (by omega) law H (factors A g m n K C) (factors_meas A g m n hm C)
    (mul_nonneg (prod_nonneg fun _ _ => hn _) (pow_nonneg (pCost_pos A).le _))
    (factors_jet_through h hk hn ho hc)
  refine JetBd.mono ?_ (cost_cover P.odd C (pCost_pos A).le hn)
  intro φ hp f hf
  let I := units (parent a P.L) univ Z \ occ C
  have hi : ∀ x ∈ I, parent a P.L x ∈ Z := fun _ hx => (mem_filter.mp (mem_sdiff.mp hx).1).2
  obtain ⟨h₁,h₂⟩ := ha' φ hp f hf
  obtain ⟨h₃,h₄⟩ := v_product_through h he hp hf I hi
  simp only [wgt,if_pos ho,E,v,p,Pi.mul_apply,Finset.prod_apply]
  refine ⟨h₁.mul h₃,(Jn_mul_le h₁ h₃ 0).trans ?_⟩
  refine (mul_le_mul h₂ h₄ (Jn_nonneg ..) ((Jn_nonneg ..).trans h₂)).trans_eq ?_
  exact mul_right_comm _ _ _

theorem step_jet_through (hR : 1 < diskRadius A) (X : Finset (Site a)) :
    JetBd A.S.rg.h P.κ X (fun φ => (actual a A g m n φ).output γ
      (inNoise (L := P.L) ε φ K) X)
      (stepCost a P.L (fibreLoss P.L) (pCost A) (diskRate (diskRadius A)) k X) := by
  refine actual_extract_jet_through ha h hR γ _ ?_ (integrated_jet_through ha h he law H hm hk hn) X
  have hf := zero_le_one.trans (fibreLoss_one P.L)
  refine fun Y => nact_nonneg ?_ Y
  rintro (W|i)
  · exact mul_nonneg (pow_nonneg hf _) (hn W)
  exact mul_nonneg hf (pCost_pos A).le

end

/- Volume/Uniform 的有限前缀形式。 -/
section
open MeasureTheory Finset Filter Topology
open scoped ENNReal
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling JetN Cluster Classical
attribute [local irreducible] Dg fibreLoss
local instance (priority := high) ubEqThrough (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _
variable {a : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L]

theorem torusK_uniform_through (room : Room A) {n : ℕ} (hc : Through A g m n) (ha : 29 ≤ a) :
    let K := torusK A g m n a
    let k := bulkCost a A g m n
    (∀ X, JetBd A.S.rg.h P.κ X (K X) (k X) ∧ hCost A.S.rg.h P.κ X (K X) ≠ ⊤) ∧
      RootBound (latticeBase (D.center P.L ε)) k (1/54) := by
  induction n generalizing a with
  | zero =>
    dsimp only [bulkCost,jetCost]
    rw [torusK_zero]
    simp only [Pi.zero_apply,cost_zero,ENNReal.toReal_zero]
    exact ⟨fun _ => ⟨JetBd.zero _ _ _,by simp⟩,fun _ => ENNReal.toReal_nonneg,
      fun i => by norm_num [rootSum,jetCost,cost_zero]⟩
  | succ n ih =>
    have prev := hc.prev
    have ha' := ha.trans (Nat.le_mul_of_pos_right a P.odd.pos)
    obtain ⟨hk,hb⟩ := ih prev ha'
    let k := bulkCost (a*P.L) A g m n
    let c := fibreLoss P.L
    let d := D.center P.L ε
    let cost := stepCost a P.L c (pCost A) (diskRate (diskRadius A)) k
    have hp := pCost_pos A
    have hr : 0 ≤ diskRate (diskRadius A) := by
      have := zero_lt_one.trans room.disk
      unfold diskRate; positivity
    have hd := A.S.pos
    have ht : 0 ≤ shortBudget P d := by
      have := P.Ap
      have := P.Cp
      unfold shortBudget latticeBase d; positivity
    have hL : 180 ≤ P.L := by exact_mod_cast (show (180:ℝ) ≤ P.L by linarith [P.large])
    have hv : RootBound (latticeBase d) cost (nextBudget P d) :=
      step_sum (by omega) P.odd hL (fibreLoss_one _) hp.le hr (reserve_one _) room.gap
        (jetCost_supported (torusK_supported A g m n) _ _) hb (by norm_num) ht
        (small_jets_through ha' room.small prev) (show 27 * nextBudget P d ≤ 1 by
          have he : nextBudget P d ≤ 1/54 := room.sum
          linarith)
    have hu (X) : JetBd A.S.rg.h P.κ X (torusK A g m (n+1) a X) (cost X) := by
      rw [torusK]
      exact step_jet_through ha prev room.small (lawAt_spec A a) room.strong
        (torusK_local A g m n) (fun Y => (hk Y).1) hb.nonneg room.disk X
    refine ⟨fun X => ⟨(hu X).sharpen,ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hu X).cost⟩,
      hv.replace (by unfold latticeBase; positivity) (fun _ => ENNReal.toReal_nonneg)
        (fun X => ?_) room.sum⟩
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hu X).cost).trans_eq
      (ENNReal.toReal_ofReal (hv.nonneg X))

end

/- Volume/BulkBounds 的有限前缀形式。 -/
section
open MeasureTheory Finset Filter Topology
open scoped ENNReal
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling JetN Cluster Classical
variable {a : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L]
local instance (priority := high) bbEqThrough (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

theorem bulk_roots_through (room : Room A) {n : ℕ} (hc : Through A g m n) (ha : 29 ≤ a) :
    RootBound ((P.L:ℝ)^5) (bulkCost a A g m n) (coeff P * (D.center P.L ε)^(1/2:ℝ)) ∧
    RootBound ((P.L:ℝ)^5) (starCost a A g m n) (coeff P * (D.center P.L ε)^2) := by
  obtain ⟨hk,hb⟩ := torusK_uniform_through room hc ha
  let d := D.center P.L ε
  let B := (P.L:ℝ)^5
  have hB : 0 ≤ B := by unfold B; positivity
  have hd := A.S.pos
  have hl : d ≤ 1 := A.S.range.2.trans room.small
  have h₁ : B ≤ latticeBase d := (le_mul_of_one_le_left hB one_le_two).trans room.weight
  have hg := P.Ap
  have hh := P.Cp
  have hq : d^2 ≤ d^(1/2:ℝ) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hd hl (by norm_num)
  have hr : d^(3/4-ηB) ≤ d^(1/2:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hd hl (by norm_num [ηB])
  have hz : d^(11/4-ηB) ≤ d^2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hd hl (by norm_num [ηB])
  have he := jetCost_supported (torusK_supported (a := a) A g m n) A.S.rg.h P.κ
  have hs : Supported (starCost a A g m n) := by
    intro X hx
    simp only [starCost,torusK_supported A g m n X hx,zero_cost_zero,ENNReal.toReal_zero]
  have hle (X) : starCost a A g m n X ≤ bulkCost a A g m n X :=
    ENNReal.toReal_mono (hk X).2 (zeroCost_le room.radii _ _ _)
  constructor
  · have hu := combine_roots ha hd hB h₁ hb hb.nonneg he (fun _ => le_rfl)
      (b := P.CL*d^(1/2:ℝ)+P.A*d^(3/4-ηB)) (fun i => by
        refine weighted_real (L := P.L) (u := fun X => hCost A.S.rg.h P.κ X (torusK A g m n a X))
          (by unfold d; positivity) ?_
        rw [ENNReal.ofReal_add (by unfold d; positivity) (by unfold d; positivity)]
        exact (short_jets_through ha room.small hc (rep i)).1)
    refine hu.replace hB hu.nonneg (fun _ => le_rfl) ?_
    unfold coeff
    rw [add_mul,add_mul]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr hg.le))
      (mul_le_mul_of_nonneg_left hq (pow_nonneg hB _))
  have hu := combine_roots ha hd hB h₁ hb (fun _ => ENNReal.toReal_nonneg) hs hle
    (b := P.CL*d^2+P.A*d^(11/4-ηB)) (fun i => by
      refine weighted_real (L := P.L) (u := fun X => zeroCost A.S.rg.t X (torusK A g m n a X))
        (by unfold d; positivity) ?_
      rw [ENNReal.ofReal_add (by unfold d; positivity) (by unfold d; positivity)]
      exact (short_jets_through ha room.small hc (rep i)).2)
  refine hu.replace hB hu.nonneg (fun _ => le_rfl) ?_
  unfold coeff
  rw [add_mul,add_mul]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz hg.le)) le_rfl

theorem torusK_bounds_through (room : Room A) {n : ℕ} (hc : Through A g m n) (ha : 29 ≤ a) :
    RootBound ((P.L:ℝ)^5) (bulkCost a A g m n) (bulkConstant P * ε^(1/2:ℝ)) ∧
    RootBound ((P.L:ℝ)^5) (starCost a A g m n) (bulkConstant P * ε^2) := by
  obtain ⟨hu,hv⟩ := bulk_roots_through room hc ha
  have hk : 0 ≤ coeff P := by have := P.Ap; have := P.Cp; unfold coeff; positivity
  have he := A.S.small.range.1
  have hh := P.Ap
  have h := A.S.range.2.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one : P.A ≤ 1 + P.A) he.le)
  constructor
  · refine hu.replace (by positivity) hu.nonneg (fun _ => le_rfl) ?_
    rw [bulkConstant,mul_assoc]
    refine mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow A.S.pos.le h (by norm_num :
      (0:ℝ) ≤ 1/2)).trans ?_) hk
    rw [Real.mul_rpow (by positivity) he.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  refine hv.replace (by positivity) hv.nonneg (fun _ => le_rfl) ?_
  rw [bulkConstant,mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ A.S.pos.le h _) hk

end
end
end ConformalPhi4.Volume
