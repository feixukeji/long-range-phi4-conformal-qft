import ConformalPhi4.WardBlockFlow

/-! An independently differentiated cell weight on the torus. -/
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
local instance (priority := high) bulkSiteEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _

variable {u v : Activities a} {b c : ℝ}

lemma NormBound.plus (hu : NormBound A P.κ u b) (hv : NormBound A P.κ v c) :
    NormBound A P.κ (u+v) (b+c) := by
  obtain ⟨hl,hs,k,hk,hr,hj⟩ := hu
  obtain ⟨hl',hs',k',hk',hr',hj'⟩ := hv
  refine ⟨fun X => (localRing 1 X).add_mem (hl X) (hl' X),fun X hn => ?_,k+k',
    fun X hn => ?_,hr.add hr',fun X => (hj X).add (hj' X)⟩
  · rw [Pi.add_apply,hs X hn,hs' X hn,add_zero]
  rw [Pi.add_apply,hk X hn,hk' X hn,add_zero]

lemma NormBound.minus (hu : NormBound A P.κ u b) (hv : NormBound A P.κ v c) :
    NormBound A P.κ (u-v) (b+c) := by
  obtain ⟨hl,hs,k,hk,hr,hj⟩ := hu
  obtain ⟨hl',hs',k',hk',hr',hj'⟩ := hv
  refine ⟨fun X => (localRing 1 X).sub_mem (hl X) (hl' X),fun X hn => ?_,k+k',
    fun X hn => ?_,hr.add hr',fun X => (hj X).sub (hj' X)⟩
  · rw [Pi.sub_apply,hs X hn,hs' X hn,sub_zero]
  rw [Pi.add_apply,hk X hn,hk' X hn,add_zero]

variable [NeZero P.L]

abbrev CellWeight (A : D.Dynamics P ε) := ∀ i, BMS.Field A.S.rg.σ A.S.rg.hσ {i} → ℂ

def pinnedCell (a : ℕ) (A : D.Dynamics P ε) (y : Blk) (v : CellWeight A)
    (i : Site a) (φ : Sm) :=
  if i = residue a y then v y (restrictSmooth A.S.rg.σ A.S.rg.hσ {y} φ) else 0

def pinnedUnit (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (y : Blk) (v : CellWeight A) : Sequence :=
  fun a _ Y φ => unitA Adj Y (fun i => pinnedCell a A y v i φ)
    (atField (torusK A g m n a) φ) (project a {y}) Y

variable {w : CellWeight A} (hw : BMS.Unit.Good {y} A.S.rg.h A.S.rg.t w)
  (hy : y.lev = 0) (hc : A.Critical g m) (room : Room A) (ha : 29 ≤ a)

include hw in
omit [NeZero a] [NeZero P.L] in
lemma pinned_unit_line : UnitLine A.S.rg.h (pinnedCell a A y w) := by
  intro i φ hp f hf
  by_cases h : i = residue a y
  swap
  · have he : along (pinnedCell a A y w i) φ f = fun _ => 0 := by
      ext; simp [along,pinnedCell,h]
    rw [he]
    exact ⟨contDiff_const,by simp⟩
  subst i
  let R := restrictSmooth A.S.rg.σ A.S.rg.hσ {y}
  have hd := (hw y (mem_singleton_self _)).1.fixed.smooth 0
  have he : along (pinnedCell a A y w (residue a y)) φ f =
      fun t => w y (R φ + t • R f) := by
    funext t; rw [along,pinnedCell,if_pos rfl,map_add,map_smul]
  rw [he]
  refine ⟨hd.comp (contDiff_const.add (contDiff_id.smul contDiff_const)),?_⟩
  have hv : directionNorm _ _ _ (R f) ≤ A.S.rg.h :=
    directionNorm_restrict_le f (h_pos A).le (fun x hx => by
      rw [mem_singleton.mp hx]; exact hf.2 _ (mem_singleton_self _))
  apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 2)).mp
  rw [ENNReal.ofReal_ofNat]
  exact (diagonalJet_le_activityJet _ (h_pos A) hd _ _ hv (n := 9) le_rfl).trans
    ((hw _ (mem_singleton_self _)).2 _).1

include hw in
lemma pinned_cell_local (g m : ℝ) (n : ℕ) : Local (pinnedUnit A g m n y w a) := by
  apply local_of_parametric
  intro β _ u X hu
  refine Finset.measurable_sum _ fun S hS => Measurable.mul
    (Finset.measurable_prod _ fun i hi => ?_)
    (Finset.measurable_prod _ fun Y hy => (torusK_local A g m n).eval ?_)
  · have hx : i ∈ X := by rw [← (mem_filter.mp hS).2]; exact mem_union_left _ (mem_sdiff.mp hi).1
    by_cases hh : i = residue a y
    swap
    · simp [pinnedCell,hh]
    subst i
    have hm := local_activity (hw _ (mem_singleton_self _)).1 (S := region 1 X)
      (by
        intro b hb z hz
        rw [mem_singleton.mp hb] at hz
        refine ⟨_,hx,fun j => ?_⟩
        simp only [Nat.cast_one,one_mul]
        exact mem_cube.mp (cb_sub_cube hz) j) 0
    simp only [zero_add] at hm
    obtain ⟨p,hp,he⟩ := hm.exists_eq_measurable_comp
    simp only [pinnedCell]
    exact (show Measurable ((fun ψ => w y (restrictSmooth A.S.rg.σ A.S.rg.hσ {y} ψ)) ∘ u)
      from by rw [he]; exact hp.comp (measurable_pi_lambda _ fun z => hu z.val z.property))
  have hh := (mem_fams.mp (fat_info (mem_filter.mp hS).1).1).1 Y hy
  rintro z ⟨b,hb,hz⟩; exact hu z ⟨b,hh hb,hz⟩

include hw hc hy room ha in
lemma pinned_norm (n : ℕ) :
    NormBound A P.κ (pinnedUnit A g m n y w a) (unitPrice ((P.L:ℝ)^5) (1/54) 1) := by
  let k := bulkCost a A g m n
  obtain ⟨hk,ht⟩ := torusK_uniform room hc n ha
  have hl : 1 ≤ (P.L:ℝ)^5 := one_le_pow₀ P.L1.le
  have hr := ht.weaken (zero_le_one.trans hl)
    ((le_mul_of_one_le_left (zero_le_one.trans hl) one_le_two).trans room.weight)
  refine seed_norm (pinned_cell_local hw g m n) ?_
    (k := unitCap k (project a {y})) ⟨unitCap_nonneg hr.nonneg _,fun x => ?_⟩
    (unit_jet (pinned_unit_line hw) P.κp.le hr.nonneg (fun X => (hk X).1) _)
  · intro X hX
    funext φ
    exact by_contra fun h => hX (unit_conn (fun _ _ => adj_symm)
      (projected_conn P.odd.pos (Wick.single_poly _ hy))
      (support_at (torusK_supported A g m n) φ) h)
  exact (unit_total hl hr (by norm_num) _ _).trans
    (price_mono hl (by norm_num) ((project_card_le a {y}).trans (card_singleton _).le))

lemma pinned_at (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (y : Blk) (w : CellWeight A) :
    At (residue a y) (pinnedUnit A g m n y w a) := by
  intro X hn
  funext φ
  exact by_contra fun h => hn (unit_contains h (residue_mem_project _ (mem_singleton_self _)))

end
end ConformalPhi4.Volume
