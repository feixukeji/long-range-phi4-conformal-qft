import ConformalPhi4.UV.Prefix.Input

/-! 同一周期算子在有限前缀上的估计。不假设此后仍处于临界盒。 -/
namespace ConformalPhi4.Volume
noncomputable section
open Flow.FC.UV (Through)
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

/- Volume/Actual 的有限前缀形式。 -/
section
open Finset MeasureTheory
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical
variable {a : ℕ} [NeZero a] {W : Finset Blk} {l : Blk} {φ : Sm}
  {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε g m : ℝ}
  {A : D.Dynamics P ε}

theorem quartic_pos_through {n : ℕ} (h : Through A g m n) : 0 < quartic A g m n := by
  unfold quartic
  linarith [A.budget.box.quartic,A.S.rg.gp,(abs_le.mp (h.quartic)).1]
variable (ha : 29 ≤ a) {n : ℕ} (h : Through A g m n)
include ha h

theorem actual_zero_through (φ : Sm) (hl : l.lev = 1) (hw : W ∈ sm P.L l) :
    (actual a A g m n φ).F₀ (project a W) (residue a l) = localZero A g m n W l :=
  pinnedExtract_eq ha P.odd.pos hl hw (fun t _ => translate_F₀ (M := A.J.M) P.odd (h.adm) t W l)

theorem actual_field_through (hp : φ ∈ periodicSet a) (hl : l.lev = 1) (hw : W ∈ sm P.L l) :
    (actual a A g m n φ).F₁ (project a W) (residue a l) = localField A g m n φ W l := by
  refine pinnedExtract_eq (F := localField A g m n φ) ha P.odd.pos hl hw ?_
  intro t ht
  have he := translate_F₁ (M := A.J.M) P.odd (h.adm) t W l φ
  rw [offset_periodic hp ht] at he
  exact he

theorem actual_vacuum_through (φ : Sm) (hl : l.lev = 1) :
    (actual a A g m n φ).blockE l = ∑ W ∈ sm P.L l, localZero A g m n W l :=
  sum_congr rfl fun _ hw => actual_zero_through ha h φ hl hw

theorem actual_extract_through (hp : φ ∈ periodicSet a) (hl : l.lev = 1) (hw : W ∈ sm P.L l) :
    (actual a A g m n φ).blockF W l = localZero A g m n W l + localField A g m n φ W l :=
  congrArg₂ (· + ·) (actual_zero_through ha h φ hl hw) (actual_field_through ha h hp hl hw)

end

/- Volume/ActualDisk 的有限前缀形式。 -/
section
open Finset MeasureTheory
open scoped ENNReal
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling JetN ActBound Classical
local instance (priority := high) aDiskEqThrough (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _
variable {a : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε} {σ : ℕ} {hσ : 2 ≤ σ}
  {l : Blk} {Y : Finset Blk}

lemma shift_eq_through (ha : 29 ≤ a) {n : ℕ} (h : Through A g m n) (i : Site a)
    (z : Finset (Site a) → ℂ) {φ : Sm} (hp : φ ∈ periodicSet a) :
    shiftBlock a (baseLog A g m n) (counterLog A g m n) z φ i =
      perturbBlock A g m n (upper rep i) (fun W => -z (project a W))
        (restrictSmooth A.S.rg.σ A.S.rg.hσ {upper rep i} φ) := by
  let l := upper rep i
  have hi : residue a l = i := reduce_rep i
  have ht := small_prod ha P.odd.pos l (fun W => Complex.exp (z W * counterLog A g m n φ W i))
  rw [hi] at ht
  rw [shiftBlock,perturbBlock,sub_eq_add_neg,Complex.exp_add,Complex.exp_add,
    ← sum_neg_distrib,Complex.exp_sum,Complex.exp_sum]
  congr 1
  refine Eq.trans ?_ (ht.symm.trans ?_)
  · congr!
  refine prod_congr rfl fun W hw => ?_
  have he := actual_extract_through ha h hp (l := l) rfl hw
  rw [Slice.blockF,hi] at he
  rw [neg_mul,neg_neg, counterLog,he]; rfl

theorem actual_disk_through (ha : 29 ≤ a) {n : ℕ} (h : Through A g m n) :
    Disk (a := a) A.S.rg.h P.κ (diskRadius A) (baseLog A g m n) (counterLog A g m n) := by
  constructor
  · intro φ _ f _ i
    have ht := A.trace_bound (X := {upper rep i}) (i := 1) (by simp [upper,block])
    exact (regular_path (ht.potential_regular MeasurableSet.univ _ _ _) φ f).neg
  · intro φ _ f _ W i
    have ht := A.trace_bound (X := {block 1 (rep i)}) (i := 1) (by simp [block])
    exact contDiff_const.add (regular_path (ht.extract_regular A.J.D P.odd _ _ _) φ f)
  intro z hz i
  let l := upper rep i
  let u := fun W => -z (project a W)
  have hu (W) (hw : W ∈ sm P.L l) : ‖u W‖ ≤ 2*diskRadius A := by
    obtain ⟨hw',hn,_⟩ := (mem_sm_iff P.odd.pos).mp hw
    unfold u; rw [norm_neg]
    exact hz _ (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
      projected_conn P.odd.pos hw',(project_card_le _ _).trans hn⟩)
  have hb : fieldNorm A.S.rg.h P.κ (perturbBlock A g m n l u) ≤ ENNReal.ofReal 4 := by
    rw [show ENNReal.ofReal 4 = 4 by norm_num]
    exact ((A.J.H.extractionStability (1/64) (A.input g m n)
      (by norm_num) (by norm_num) (h.adm)).2.2.1 l rfl).2 u hu
  obtain ⟨K,hK⟩ := perturb_regular A g m n l u
  rw [← hK] at hb
  refine JetBd.congr (u := fun ψ => K (restrictSmooth A.S.rg.σ A.S.rg.hσ {l} ψ)) ?_
    (fun ψ hp => by rw [shift_eq_through ha h i z hp,hK])
  intro φ hp f hf
  have he : along (fun ψ => K (restrictSmooth A.S.rg.σ A.S.rg.hσ {l} ψ)) φ f =
      fun t => K (restrictSmooth A.S.rg.σ A.S.rg.hσ {l} φ + t • restrictSmooth A.S.rg.σ A.S.rg.hσ {l} f) :=
    funext fun t => by rw [along,map_add,map_smul]
  have hd : directionNorm A.S.rg.σ A.S.rg.hσ {l}
      (restrictSmooth A.S.rg.σ A.S.rg.hσ {l} f) ≤ A.S.rg.h := by
    refine directionNorm_restrict_le f (h_pos A).le ?_
    intro x hx; rw [mem_singleton.mp hx]
    exact hf.2 (rep i) (by simp)
  rw [he]
  refine ⟨K.smooth.comp (contDiff_const.add (contDiff_id.smul contDiff_const)),?_⟩
  have hh := K.line_bound (h_pos A) (by norm_num) hb (restrictSmooth _ _ _ φ) _ hd 0
  rw [zero_smul,add_zero,largeReg_restrictSmooth,prod_singleton] at hh
  rw [reg,prod_singleton]
  exact hh

theorem vacuum_inv_through (ha : 29 ≤ a) {n : ℕ} (h : Through A g m n) (i : Site a) :
    ‖((actual a A g m n 0).vac i)⁻¹‖ ≤ 2 := by
  have hv := (actual a A g m n 0).blockE_eq (f := rep) reduce_rep P.odd ha i
  have he := actual_vacuum_through (a := a) ha h 0 (l := upper rep i) rfl
  rw [← hv,he,← Complex.exp_neg,Complex.norm_exp]
  have hb := ((A.J.H.extractionStability (1/64) (A.input g m n)
    (by norm_num) (by norm_num) (h.adm)).2.2.1 (upper rep i) rfl).1
  exact (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ((norm_neg _).le.trans hb))).trans_eq
    (Real.exp_log (by norm_num))
variable [NeZero P.L]

theorem actual_extract_jet_through (ha : 29 ≤ a) {n : ℕ} (h : Through A g m n) (hR : 1 < diskRadius A)
    (γ : Measure Sm) (K : Sm → Activities (a*P.L)) {k : Pol a ℝ} (hn : ∀ Y, 0 ≤ k Y)
    (hk : ∀ Y, JetBd A.S.rg.h P.κ Y (fun φ => (actual a A g m n φ).integrated γ (K φ) Y) (k Y))
    (X : Finset (Site a)) :
    JetBd A.S.rg.h P.κ X (fun φ => (actual a A g m n φ).output γ (K φ) X)
      (exCost (diskRate (diskRadius A)) k X) := by
  have h₀ := (actual_disk_through ha h).extracted hR
    (K := fun φ => (actual a A g m n φ).integrated γ (K φ)) hk X
  let c := (∏ i ∈ X, (actual a A g m n 0).vac i)⁻¹
  have hc : ‖c‖ ≤ 2^X.card := by
    unfold c
    rw [← prod_inv_distrib,norm_prod,← prod_const]
    exact prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => vacuum_inv_through ha h _)
  have hr : 0 ≤ diskRate (diskRadius A) := by
    have : 0 < diskRadius A := by linarith
    unfold diskRate; positivity
  have hj : ∀ Y, 0 ≤ (k + jpCost a (diskRate (diskRadius A))) Y :=
    fun Y => add_nonneg (hn Y) (nact_nonneg (fun _ => hr) _)
  refine ((h₀.smul c).mono (c := exCost (diskRate (diskRadius A)) k X)
    (mul_le_mul_of_nonneg_right hc (nact_nonneg (by rintro (Y|W); exact hj Y; exact hr) _))).congr ?_
  intro φ hp
  have hv : (actual a A g m n φ).vac = (actual a A g m n 0).vac := by
    funext i; simp only [Slice.vac,actual,Slice.initial]
  have hu : (actual a A g m n φ).grouped = fun i => Complex.exp (baseLog A g m n φ i) :=
    funext (actual_grouped A g m n hp)
  have hf : (actual a A g m n φ).factor = fun W i => Complex.exp (counterLog A g m n φ W i) := by
    funext W i; rw [Slice.factor,counterLog]
  rw [Slice.output,hv,hu,hf]

end

/- Volume/Coarse 的有限前缀形式。 -/
section
open Finset MeasureTheory
open scoped Pointwise
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Extraction Classical
variable {a L σ : ℕ} {l : Blk} {φ : Sm}
  {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε g m : ℝ}
  {A : D.Dynamics P ε}

theorem next_couplings_through {n : ℕ} (h : Through A g m n) :
    let u := A.input g m n
    nextCouplings P.L (scalingDimension ε) A.J.D.cov u.g u.m
      (stepRCoef P.L ε A.J.D.cov A.J.M.P u) =
      ((A.input g m (n+1)).g,(A.input g m (n+1)).m) := by
  dsimp only
  unfold Dynamics.input
  rw [h.step]
  unfold stepRCoef
  rw [show -(3-ε)/2 = -(2*scalingDimension ε) by unfold scalingDimension; ring]
  rfl
variable [NeZero a] [NeZero P.L]
local instance (priority := high) coarseEqThrough (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

theorem actual_coarse_through (ha : 29 ≤ a) {n : ℕ} (h : Through A g m n) (hp : φ ∈ periodicSet a) :
    (actual a A g m n φ).coarse = siteWeight a A g m (n+1) φ := by
  funext i
  let s := actual a A g m n φ
  let l := upper rep i
  have hl : l.lev = 1 := rfl
  have hi : residue a l = i := reduce_rep i
  have hv : s.vac i = ∏ W ∈ sm P.L l, Complex.exp (s.F₀ (project a W) i) := by
    rw [small_prod ha P.odd.pos l (fun W => Complex.exp (s.F₀ W i)),hi]; unfold Slice.vac; congr!
  have hf : newW s.grouped s.factor (small a) i =
      s.grouped i * ∏ W ∈ sm P.L l, s.factor (project a W) i := by
    rw [small_prod ha P.odd.pos l (fun W => s.factor W i),hi]; unfold newW; congr!
  have hf' : ∏ W ∈ sm P.L l, s.factor (project a W) i =
      (∏ W ∈ sm P.L l, Complex.exp (s.F₀ (project a W) i)) *
        Complex.exp (∑ W ∈ sm P.L l, localField A g m n φ W l) := by
    rw [Complex.exp_sum,← prod_mul_distrib]
    refine prod_congr rfl fun W hw => ?_
    have hw' := actual_field_through ha h hp hl hw
    rw [hi] at hw'
    rw [← Complex.exp_add,← hw']; rfl
  have hu := potential_nextCouplings A.local_est P.odd (A.input g m n) (h.adm) hl
    (restrictSmooth A.S.rg.σ A.S.rg.hσ {l} φ)
  dsimp only at hu
  erw [next_couplings_through h] at hu
  change s.coarse i = _
  rw [Slice.coarse,hf,hf',← hv,mul_left_comm (s.grouped i),inv_mul_cancel_left₀ (s.vac_ne i)]
  have hs := actual_grouped A g m n hp i
  change s.grouped i = _ at hs
  have hw := bare_potential A.S.rg.hσ (NeZero.pos a) hp (quartic A g m (n+1))
    (massTerm A g m (n+1)) (D.P (scalingDimension ε) 0 1 0) l
  rw [show reduce a l.pos = i from hi,quartic_eq,massTerm_eq,← wick_next A] at hw
  rw [hs,← Complex.exp_add,siteWeight,← wick_next A,hw]
  erw [hu,neg_sub,sub_eq_add_neg,add_comm]
  rfl

end
end
end ConformalPhi4.Volume
