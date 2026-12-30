import ConformalPhi4.WardBlockComplexJet

/-! Simultaneous extraction estimates on the coupling disk. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins Cluster
open Dynamics FSp JetN
set_option maxHeartbeats 600000
set_option maxRecDepth 2800
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g m C B}
  {a : ℕ} [NeZero a] {n : ℕ} {y : Blk} {X : Finset Blk}
local instance (priority := high) complexExtrEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _

open ActBound
variable [NeZero P.L] {x : A.Tangent} {φ : Sm} {w : ℂ} {W : Finset Blk} {l : Blk}
    (hc : A.Critical g m) (hx : ‖x‖ ≤ 1/10) (hz : ‖w‖ ≤ 2)

def fieldAt (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (x : A.Tangent) (w : ℂ) (φ : Sm)
    (W : Finset Blk) (l : Blk) :=
  stepF₁ P.L ε A.J.D.cov A.J.M.P (diskInput A g m n x w) W l
    (restrictSmooth A.S.rg.σ A.S.rg.hσ {l} φ)

lemma disc_grouped (hp : φ ∈ periodicSet a) (A : D.Dynamics P ε) (g m : ℝ)
    (n : ℕ) (x : A.Tangent) (w : ℂ) (i : Site a) :
    (discSlice a A g m n x w φ).grouped i =
      Complex.exp (-coarsePotential P.L ε A.J.D.cov (diskInput A g m n x w).g
        (diskInput A g m n x w).m (restrictSmooth A.S.rg.σ A.S.rg.hσ {upper rep i} φ)) := by
  have hi : Lift {i} rep := by
    refine ⟨fun _ _ => reduce_rep _,?_⟩
    intro x hx y hy _
    rw [mem_singleton.mp hx,mem_singleton.mp hy]
    exact ConformalPhi4.Lattice.touch_refl _
  have he : ((univ : Finset (Site (a*P.L))).filter (fun x => parent a P.L x = i)).image
      (lower P.L rep) = kids P.L {upper rep i} := by
    have hh := children_kids P.odd hi
    simp only [children,mem_singleton,image_singleton] at hh
    exact hh
  have hl : ∀ l ∈ ({upper rep i} : Finset Blk), l.lev = 0+1 := by simp [upper,block]
  have hf := complex_partial P.odd A.S.rg.hσ hl (subset_refl _) φ ε A.J.D.cov
    (diskInput A g m n x w).g (diskInput A g m n x w).m
  rw [scaled_kids P.odd hl,potential_full] at hf
  rw [coarsePotential,← hf,← sum_neg_distrib,Complex.exp_sum,← he,prod_image (lower_inj reduce_rep).injOn]
  refine prod_congr rfl fun j _ => ?_
  have hv := complex_base hp A g m n x w (lower P.L rep j)
  rw [residue_lower reduce_rep] at hv
  exact hv

include hc hx hz in
theorem c_actual_zero (ha : 29 ≤ a) (n : ℕ) (φ : Sm) (hl : l.lev = 1) (hw : W ∈ sm P.L l) :
    (discSlice a A g m n x w φ).F₀ (project a W) (residue a l) = stepF₀ P.L ε A.J.D.cov A.J.M.P (diskInput A g m n x w) W l :=
  pinnedExtract_eq ha P.odd.pos hl hw (fun t _ => translate_F₀ (M := A.J.M) P.odd (disk_adm hc hx hz n) t W l)

include hc hx hz in
theorem c_actual_field (ha : 29 ≤ a) (n : ℕ) (hp : φ ∈ periodicSet a) (hl : l.lev = 1) (hw : W ∈ sm P.L l) :
    (discSlice a A g m n x w φ).F₁ (project a W) (residue a l) = fieldAt A g m n x w φ W l := by
  refine pinnedExtract_eq (F := fieldAt A g m n x w φ) ha P.odd.pos hl hw ?_
  intro t ht
  have he := translate_F₁ (M := A.J.M) P.odd (disk_adm hc hx hz n) t W l φ
  rw [offset_periodic hp ht] at he
  exact he

include hc hx hz in
theorem c_actual_vacuum (ha : 29 ≤ a) (n : ℕ) (φ : Sm) (hl : l.lev = 1) :
    (discSlice a A g m n x w φ).blockE l = ∑ W ∈ sm P.L l, stepF₀ P.L ε A.J.D.cov A.J.M.P (diskInput A g m n x w) W l :=
  sum_congr rfl fun _ hw => c_actual_zero hc hx hz ha n φ hl hw

include hc hx hz in
theorem c_actual_extract (ha : 29 ≤ a) (n : ℕ) (hp : φ ∈ periodicSet a) (hl : l.lev = 1) (hw : W ∈ sm P.L l) :
    (discSlice a A g m n x w φ).blockF W l = stepF₀ P.L ε A.J.D.cov A.J.M.P (diskInput A g m n x w) W l + fieldAt A g m n x w φ W l :=
  congrArg₂ (· + ·) (c_actual_zero hc hx hz ha n φ hl hw) (c_actual_field hc hx hz ha n hp hl hw)

def c_baseLog (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (x : A.Tangent) (w : ℂ) (φ : Sm) (i : Site a) :=
  -coarsePotential P.L ε A.J.D.cov (diskInput A g m n x w).g (diskInput A g m n x w).m
    (restrictSmooth A.S.rg.σ A.S.rg.hσ {upper rep i} φ)

def c_counterLog (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (x : A.Tangent) (w : ℂ) (φ : Sm) (W : Finset (Site a)) (i : Site a) :=
  (discSlice a A g m n x w φ).F₀ W i + (discSlice a A g m n x w φ).F₁ W i

def c_perturbBlock (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (x : A.Tangent) (w : ℂ) (l : Blk)
    (z : Finset Blk → ℂ) (ψ : BMS.Field A.S.rg.σ A.S.rg.hσ {l}) :=
  Complex.exp (-coarsePotential P.L ε A.J.D.cov (diskInput A g m n x w).g (diskInput A g m n x w).m ψ -
    ∑ W ∈ sm P.L l, z W * (stepF₀ P.L ε A.J.D.cov A.J.M.P (diskInput A g m n x w) W l +
      stepF₁ P.L ε A.J.D.cov A.J.M.P (diskInput A g m n x w) W l ψ))

omit [NeZero P.L] in
lemma c_perturb_regular (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (x : A.Tangent) (w : ℂ) (l : Blk)
    (z : Finset Blk → ℂ) : Regular (c_perturbBlock A g m n x w l z) := by
  have ht := A.trace_bound (X := {l}) (i := l.lev) (by simp)
  refine (Regular.sub (ht.potential_regular MeasurableSet.univ _ _ _).neg
    (Regular.sum _ fun W _ => (Regular.const (z W)).mul
      ((Regular.const _).add (ht.extract_regular A.J.D P.odd _ W _)))).exp

include hc hx hz in
lemma c_shift_eq (ha : 29 ≤ a) (n : ℕ) (i : Site a)
    (z : Finset (Site a) → ℂ) {φ : Sm} (hp : φ ∈ periodicSet a) :
    shiftBlock a (c_baseLog A g m n x w) (c_counterLog A g m n x w) z φ i =
      c_perturbBlock A g m n x w (upper rep i) (fun W => -z (project a W))
        (restrictSmooth A.S.rg.σ A.S.rg.hσ {upper rep i} φ) := by
  let l := upper rep i
  have hi : residue a l = i := reduce_rep i
  have ht := small_prod ha P.odd.pos l (fun W => Complex.exp (z W * c_counterLog A g m n x w φ W i))
  rw [hi] at ht
  rw [shiftBlock,c_perturbBlock,sub_eq_add_neg,Complex.exp_add,Complex.exp_add,
    ← sum_neg_distrib,Complex.exp_sum,Complex.exp_sum]
  congr 1
  refine Eq.trans ?_ (ht.symm.trans ?_)
  · congr!
  refine prod_congr rfl fun W hw => ?_
  have he := c_actual_extract hc hx hz ha n hp (l := l) rfl hw
  rw [Slice.blockF,hi] at he
  rw [neg_mul,neg_neg, c_counterLog,he]; rfl

include hc hx hz in
theorem c_actual_disk (ha : 29 ≤ a) (n : ℕ) :
    Disk (a := a) A.S.rg.h P.κ (diskRadius A) (c_baseLog A g m n x w) (c_counterLog A g m n x w) := by
  constructor
  · intro φ _ f _ i
    have ht := A.trace_bound (X := {upper rep i}) (i := 1) (by simp [upper,block])
    exact (regular_path (ht.potential_regular MeasurableSet.univ _ _ _) φ f).neg
  · intro φ _ f _ W i
    have ht := A.trace_bound (X := {block 1 (rep i)}) (i := 1) (by simp [block])
    exact contDiff_const.add (regular_path (ht.extract_regular A.J.D P.odd _ _ _) φ f)
  intro z hz2 i
  let l := upper rep i
  let u := fun W => -z (project a W)
  have hu (W) (hw : W ∈ sm P.L l) : ‖u W‖ ≤ 2*diskRadius A := by
    obtain ⟨hw',hn,_⟩ := (mem_sm_iff P.odd.pos).mp hw
    unfold u; rw [norm_neg]
    exact hz2 _ (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
      projected_conn P.odd.pos hw',(project_card_le _ _).trans hn⟩)
  have hb : fieldNorm A.S.rg.h P.κ (c_perturbBlock A g m n x w l u) ≤ ENNReal.ofReal 4 := by
    rw [show ENNReal.ofReal 4 = 4 by norm_num]
    exact ((A.J.H.extractionStability (1/64) (diskInput A g m n x w)
      (by norm_num) (by norm_num) (disk_adm hc hx hz n)).2.2.1 l rfl).2 u hu
  obtain ⟨K,hK⟩ := c_perturb_regular A g m n x w l u
  rw [← hK] at hb
  refine JetBd.congr (u := fun ψ => K (restrictSmooth A.S.rg.σ A.S.rg.hσ {l} ψ)) ?_
    (fun ψ hp => by rw [c_shift_eq hc hx hz ha n i z hp,hK])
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

include hc hx hz in
theorem c_vacuum_inv (ha : 29 ≤ a) (n : ℕ) (i : Site a) :
    ‖((discSlice a A g m n x w 0).vac i)⁻¹‖ ≤ 2 := by
  have hv := (discSlice a A g m n x w 0).blockE_eq (f := rep) reduce_rep P.odd ha i
  have he := c_actual_vacuum (a := a) hc hx hz ha n 0 (l := upper rep i) rfl
  rw [← hv,he,← Complex.exp_neg,Complex.norm_exp]
  have hb := ((A.J.H.extractionStability (1/64) (diskInput A g m n x w)
    (by norm_num) (by norm_num) (disk_adm hc hx hz n)).2.2.1 (upper rep i) rfl).1
  exact (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ((norm_neg _).le.trans hb))).trans_eq
    (Real.exp_log (by norm_num))



include hc hx hz in
theorem c_actual_extract_jet (ha : 29 ≤ a) (n : ℕ) (hR : 1 < diskRadius A)
    (γ : Measure Sm) (K : Sm → Activities (a*P.L)) {k : Pol a ℝ} (hn : ∀ Y, 0 ≤ k Y)
    (hk : ∀ Y, JetBd A.S.rg.h P.κ Y (fun φ => (discSlice a A g m n x w φ).integrated γ (K φ) Y) (k Y))
    (X : Finset (Site a)) :
    JetBd A.S.rg.h P.κ X (fun φ => (discSlice a A g m n x w φ).output γ (K φ) X)
      (exCost (diskRate (diskRadius A)) k X) := by
  have h₀ := (c_actual_disk hc hx hz ha n).extracted hR
    (K := fun φ => (discSlice a A g m n x w φ).integrated γ (K φ)) hk X
  let c := (∏ i ∈ X, (discSlice a A g m n x w 0).vac i)⁻¹
  have hc : ‖c‖ ≤ 2^X.card := by
    unfold c
    rw [← prod_inv_distrib,norm_prod,← prod_const]
    exact prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => c_vacuum_inv hc hx hz ha n _)
  have hr : 0 ≤ diskRate (diskRadius A) := by
    have : 0 < diskRadius A := by linarith
    unfold diskRate; positivity
  have hj : ∀ Y, 0 ≤ (k + jpCost a (diskRate (diskRadius A))) Y :=
    fun Y => add_nonneg (hn Y) (nact_nonneg (fun _ => hr) _)
  refine ((h₀.smul c).mono (c := exCost (diskRate (diskRadius A)) k X)
    (mul_le_mul_of_nonneg_right hc (nact_nonneg (by rintro (Y|W); exact hj Y; exact hr) _))).congr ?_
  intro φ hp
  have hv : (discSlice a A g m n x w φ).vac = (discSlice a A g m n x w 0).vac := by
    funext i; simp only [Slice.vac,discSlice]
  have hu : (discSlice a A g m n x w φ).grouped = fun i => Complex.exp (c_baseLog A g m n x w φ i) :=
    funext (disc_grouped hp A g m n x w)
  have hf : (discSlice a A g m n x w φ).factor = fun W i => Complex.exp (c_counterLog A g m n x w φ W i) := by
    funext W i; rw [Slice.factor,c_counterLog]
  rw [Slice.output,hv,hu,hf]

end
end ConformalPhi4.Volume
