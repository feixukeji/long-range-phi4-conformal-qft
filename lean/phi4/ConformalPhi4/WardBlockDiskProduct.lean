import ConformalPhi4.WardBlockPolynomial

/-! Holomorphic extension of each product in the fluctuation expansion. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins Cluster
open Dynamics FSp JetN
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g m C B}
  {a : ℕ} [NeZero a] {n : ℕ} {y : Blk} {X : Finset Blk}
local instance (priority := high) diskProdEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _
variable [NeZero P.L] {x : A.Tangent} {φ : Sm} {z : ℂ}
    (hc : A.Critical g m) (he : P.A*ε ≤ 1) (hx : ‖x‖ ≤ 1/10)
    (hz : ‖z‖ ≤ 2) (ha : 29 ≤ a) (hφ : φ ∈ periodicSet a)

variable (room : Room A)

def diskBase (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent) (φ : Sm)
    (i : Site a) (z : ℂ) :=
  cellFactor ((A.input g m k).g + z*dotG A x) ((A.input g m k).m + z*dotM A x)
    (ctAt P.L ε A.J.D.cov) (restrictSmooth A.S.rg.σ A.S.rg.hσ {sectionCell i} φ)

omit [NeZero a] [NeZero P.L] in
lemma diskBase_entire (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent)
    (φ : Sm) (i : Site a) : Differentiable ℂ (diskBase A g m k x φ i) := by
  have ht := A.trace_bound (X := {sectionCell i}) (i := 0) (by simp [sectionCell,block])
  exact (cell_change ht _ _ (dotG A x) (dotM A x) _).entire.value _

include hc he hx hz in
omit [NeZero a] [NeZero P.L] in
lemma diskBase_bound (k : ℕ) (φ : Sm) (i : Site a) :
    ‖diskBase A g m k x φ i z‖ ≤ 2 := by
  let S : Finset Blk := {sectionCell i}
  have hl : ∀ j ∈ S, j.lev = 0 := by simp [S,sectionCell,block]
  have hs := (A.local_est.stability S 0 hl (blockRegion S) (region_meas _)
    (Set.Subset.refl _) _ _ (disk_couplings hc he hx hz k)).2.1
  rw [potential_full,show -(3-ε)/2 = -(2*scalingDimension ε) by unfold scalingDimension; ring] at hs
  have h := Wick.star_stable hs (restrictSmooth A.S.rg.σ A.S.rg.hσ S φ)
  rw [card_singleton,pow_one] at h
  apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 2)).mp
  rw [ENNReal.ofReal_ofNat]
  exact (Frame.jet_value _ _ _).trans h

include hφ in
lemma diskBase_real (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent)
    (i : Site (a*P.L)) (t : ℝ) :
    diskBase A g m k x (down P.L ε φ) i t =
      (stateSlice a A (layerPath A g m k x t) φ).v i := by
  let p := layerPath A g m k x t
  have h := state_block hφ A p (sectionCell i)
  rw [Slice.blockV,show residue (a*P.L) (sectionCell i) = i from section_residue i,
    show A.S.rg.input p = diskInput A g m k x t from (disk_real A g m k x t).symm] at h
  exact h.symm

include hφ in
omit [NeZero P.L] in
lemma diskCell_real (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent)
    (i : Site a) (t : ℝ) :
    torusCells A g m k x φ a t i = stateSite a A (layerPath A g m k x t) φ i := by
  let p := layerPath A g m k x t
  have h := bare_potential A.S.rg.hσ (NeZero.pos a) hφ (A.S.rg.gbar+p.1) p.2.1
    (D.P (scalingDimension ε) 0 1 0) (sectionCell i)
  rw [show reduce a (sectionCell i).pos = i from section_residue i,state_g A p,← wick_eq A] at h
  have hm : (p.2.1 : ℂ) = (A.S.rg.input p).m := rfl
  rw [hm,show A.S.rg.input p = diskInput A g m k x t from (disk_real A g m k x t).symm] at h
  rw [stateSite,← wick_eq A]
  exact h.symm

def diskP (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent)
    (φ : Sm) (i : Site a) (ζ : Sm) (z : ℂ) :=
  torusCells A g m k (x := x) (down P.L ε φ + ζ) a z i -
    diskBase A g m k x (down P.L ε φ) i z

include hφ in
lemma diskP_real (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent)
    (i : Site (a*P.L)) {ζ : Sm} (hζ : ζ ∈ periodicSet (↑(a*P.L):ℝ)) (t : ℝ) :
    diskP A g m k x φ i ζ t = (stateSlice a A (layerPath A g m k x t) φ).p i ζ := by
  rw [diskP,diskBase_real hφ,diskCell_real (down_add_periodic hφ hζ ε)]
  rfl

def diskProduct (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent) (φ : Sm)
    (S : Finset (Finset (Site a))) (I : Finset (Site a)) (ζ : Sm) (z : ℂ) :=
  (∏ Y ∈ S, diskPatch A g m k x z a Y (down P.L ε φ + ζ)) * ∏ i ∈ I, diskP A g m k x φ i ζ z

variable (S : Finset (Finset (Site a))) (I : Finset (Site a))

lemma diskProduct_entire (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent)
    (φ ζ : Sm) : Differentiable ℂ (diskProduct A g m k x φ S I ζ) := by
  let ψ := down P.L ε φ + ζ
  have hK (Y : Finset (Site a)) : Differentiable ℂ (fun z => diskPatch A g m k x z a Y ψ) := by
    simp only [diskPatch,Pi.add_apply,chartField]
    split
    · simp only [evalData,Pi.sub_apply]
      change Differentiable ℂ (fun z => _ + (evalData A (diskData A g m k x z) _ ψ - _))
      simp_rw [disk_data_eq]
      exact ((varied_entire A g m k ψ x _).sub_const _).const_add _
    exact differentiable_const _
  have hcell (i : Site a) : Differentiable ℂ (fun z => torusCells A g m k x ψ a z i) := by
    have ht := A.trace_bound (X := {sectionCell i}) (i := 0) (by simp [sectionCell,block])
    exact (cell_change ht _ _ (dotG A x) (dotM A x) _).entire.value _
  exact (Differentiable.fun_finsetProd fun i _ => hK i).mul
    (Differentiable.fun_finsetProd fun i _ => (hcell i).sub (diskBase_entire A g m k x _ i))

include hc hx hz ha room in
lemma diskProduct_meas (k : ℕ) (φ : Sm) :
    Measurable (fun ζ => diskProduct A g m k x φ S I ζ z) := by
  let ψ := down P.L ε φ
  have hu (Y : Finset Blk) : OnBlocks Y (fun ζ : Sm => ψ+ζ) :=
    fun _ _ y _ => measurable_const.add (ev_meas_at y)
  have h₁ (i : Site a) : Measurable (fun ζ => torusCells A g m k x (ψ+ζ) a z i) := by
    let y := sectionCell i
    have h := A.trace_bound (X := {y}) (i := 0) (by simp [y,sectionCell,block])
    exact ((hu {y}).read (mem_singleton_self _)).apply
      (h.potential_regular MeasurableSet.univ _ _ _).neg.exp
  have h₂ (Y : Finset (Site a)) : Measurable (fun ζ => diskPatch A g m k x z a Y (ψ+ζ)) :=
    (disk_full hc hx hz ha room k).1.eval (fun t _ => measurable_const.add (ev_meas_at t.ofLp))
  exact (Finset.measurable_prod S (fun i _ => h₂ i)).mul
    (Finset.measurable_prod I (fun i _ => (h₁ i).sub_const _))

include hc hx hz ha room in
lemma diskProduct_bound (k : ℕ) (φ ζ : Sm) (hψ : down P.L ε φ + ζ ∈ periodicSet a)
    (hd : PW (Apart Adj) id S) (hne : ∀ Y ∈ S, Y.Nonempty) :
    ‖diskProduct A g m k x φ S I ζ z‖ ≤ (patchCost A ^ S.card * 4^I.card) *
      reg P.κ (univ : Finset (Site a)) (down P.L ε φ + ζ) := by
  have hb := disk_full hc hx hz ha room k
  have hpos := lineCost_nn A
  have hn : 0 ≤ patchCost A := by unfold patchCost; positivity
  rw [diskProduct,norm_mul,norm_prod,norm_prod,mul_right_comm (patchCost A ^ _)]
  refine mul_le_mul ?_ ?_ (prod_nonneg fun _ _ => norm_nonneg _)
    (mul_nonneg (pow_nonneg hn _) (reg_pos ..).le)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (reg_mono P.κp.le (subset_univ (U S)) _) (pow_nonneg hn _))
    rw [reg_U hd,← prod_const,← prod_mul_distrib]
    exact prod_le_prod (fun _ _ => norm_nonneg _) (fun Y hY => hb.entry hψ Y (hne Y hY))
  rw [← prod_const]
  refine prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => (norm_sub_le _ _).trans ?_
  exact (add_le_add (disk_cell hc room.small hx hz k _ i)
    (diskBase_bound hc room.small hx hz k _ i)).trans_eq (by norm_num)

end
end ConformalPhi4.Volume
