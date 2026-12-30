import ConformalPhi4.Volume.DiskExtract
import ConformalPhi4.Volume.ShortJets

/-! The simultaneous B11 disk, on actual torus activities. -/
open Finset MeasureTheory
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling JetN ActBound Classical

lemma project_card_le (a : ℕ) (W : Finset Blk) : (project a W).card ≤ W.card := card_image_le

local instance (priority := high) aDiskEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

variable {a : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε} {σ : ℕ} {hσ : 2 ≤ σ}
  {l : Blk} {Y : Finset Blk}

def baseLog (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (φ : Sm) (i : Site a) :=
  -coarsePotential P.L ε A.J.D.cov (A.input g m n).g (A.input g m n).m
    (restrictSmooth A.S.rg.σ A.S.rg.hσ {upper rep i} φ)

def counterLog (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (φ : Sm) (W : Finset (Site a)) (i : Site a) :=
  (actual a A g m n φ).F₀ W i + (actual a A g m n φ).F₁ W i

def diskRadius (_A : D.Dynamics P ε) := P.cL * (D.center P.L ε)⁻¹

lemma regular_path {k : BMS.Field σ hσ Y → ℂ} (hk : Regular k) (φ f : Sm) :
    ContDiff ℝ 9 (fun t : ℝ => k (restrictSmooth σ hσ Y (φ+t • f))) := by
  obtain ⟨K,rfl⟩ := hk
  simp only [map_add,map_smul]
  exact K.smooth.comp (contDiff_const.add (contDiff_id.smul contDiff_const))

def perturbBlock (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (l : Blk)
    (z : Finset Blk → ℂ) (ψ : BMS.Field A.S.rg.σ A.S.rg.hσ {l}) :=
  Complex.exp (-coarsePotential P.L ε A.J.D.cov (A.input g m n).g (A.input g m n).m ψ -
    ∑ W ∈ sm P.L l, z W * (localZero A g m n W l +
      stepF₁ P.L ε A.J.D.cov A.J.M.P (A.input g m n) W l ψ))

lemma perturb_regular (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (l : Blk)
    (z : Finset Blk → ℂ) : Regular (perturbBlock A g m n l z) := by
  have ht := A.trace_bound (X := {l}) (i := l.lev) (by simp)
  refine (Regular.sub (ht.potential_regular MeasurableSet.univ _ _ _).neg
    (Regular.sum _ fun W _ => (Regular.const (z W)).mul
      ((Regular.const _).add (ht.extract_regular A.J.D P.odd _ W _)))).exp

lemma shift_eq (ha : 29 ≤ a) (h : A.Critical g m) (n : ℕ) (i : Site a)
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
  have he := actual_extract ha h n hp (l := l) rfl hw
  rw [Slice.blockF,hi] at he
  rw [neg_mul,neg_neg, counterLog,he]; rfl

theorem actual_disk (ha : 29 ≤ a) (h : A.Critical g m) (n : ℕ) :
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
      (by norm_num) (by norm_num) (h.adm n)).2.2.1 l rfl).2 u hu
  obtain ⟨K,hK⟩ := perturb_regular A g m n l u
  rw [← hK] at hb
  refine JetBd.congr (u := fun ψ => K (restrictSmooth A.S.rg.σ A.S.rg.hσ {l} ψ)) ?_
    (fun ψ hp => by rw [shift_eq ha h n i z hp,hK])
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

theorem vacuum_inv (ha : 29 ≤ a) (h : A.Critical g m) (n : ℕ) (i : Site a) :
    ‖((actual a A g m n 0).vac i)⁻¹‖ ≤ 2 := by
  have hv := (actual a A g m n 0).blockE_eq (f := rep) reduce_rep P.odd ha i
  have he := actual_vacuum (a := a) ha h n 0 (l := upper rep i) rfl
  rw [← hv,he,← Complex.exp_neg,Complex.norm_exp]
  have hb := ((A.J.H.extractionStability (1/64) (A.input g m n)
    (by norm_num) (by norm_num) (h.adm n)).2.2.1 (upper rep i) rfl).1
  exact (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ((norm_neg _).le.trans hb))).trans_eq
    (Real.exp_log (by norm_num))

variable [NeZero P.L]

theorem actual_extract_jet (ha : 29 ≤ a) (h : A.Critical g m) (n : ℕ) (hR : 1 < diskRadius A)
    (γ : Measure Sm) (K : Sm → Activities (a*P.L)) {k : Pol a ℝ} (hn : ∀ Y, 0 ≤ k Y)
    (hk : ∀ Y, JetBd A.S.rg.h P.κ Y (fun φ => (actual a A g m n φ).integrated γ (K φ) Y) (k Y))
    (X : Finset (Site a)) :
    JetBd A.S.rg.h P.κ X (fun φ => (actual a A g m n φ).output γ (K φ) X)
      (exCost (diskRate (diskRadius A)) k X) := by
  have h₀ := (actual_disk ha h n).extracted hR
    (K := fun φ => (actual a A g m n φ).integrated γ (K φ)) hk X
  let c := (∏ i ∈ X, (actual a A g m n 0).vac i)⁻¹
  have hc : ‖c‖ ≤ 2^X.card := by
    unfold c
    rw [← prod_inv_distrib,norm_prod,← prod_const]
    exact prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => vacuum_inv ha h n _)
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
end ConformalPhi4.Volume
