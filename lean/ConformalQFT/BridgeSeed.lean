import ConformalQFT.BridgeNorm

/-! A translated unit insertion and the saving obtained by removing
the term of its expansion with no background polymer. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (Activities Local Supported JetBd RootBound reg Controlled along UnitLine
  unitCap Adj project Carries block rep atField)
open Mesh.Quotient (center)
open Mesh.Quotient.Marks (price price_le)
open Cluster Polymer Extraction Ins
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 6100
set_option Elab.async false
attribute [local instance high] siteEq
attribute [local irreducible] RG.Shell.step Dg Volume.fibreLoss

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε c b : ℝ} (A : D.Dynamics P ε) (J : A.S.rg.Shell) (y : A.S.rg.Point)
    {a : ℕ} [NeZero a] {K : Activities a} {B : Finset Blk}

omit [NeZero a] in
lemma seed_carries (c : ℝ) (K : Activities a) (B : Finset Blk) (H : Sm) :
    Carries (seed A y c K B H) B := by
  intro x hx X hn
  funext φ
  exact by_contra fun h => hn (Volume.unit_contains h (Volume.residue_mem_project a hx))

omit [NeZero a] in
lemma seed_support (h : Supported K) (hb : IsPoly P.L 0 B) (H : Sm) :
    Supported (seed A y c K B H) := by
  intro X hX
  funext φ
  exact by_contra fun hn => hX (Volume.unit_conn (fun _ _ => Volume.adj_symm)
    (Volume.projected_conn P.odd.pos hb) (Volume.support_at h (φ+H)) hn)

omit [NeZero a] in
lemma seed_local (h : Local K) (B : Finset Blk) (H : Sm) : Local (seed A y c K B H) := by
  apply Volume.local_of_parametric
  intro β _ u X hu
  have ht : Volume.Sees (fun t => u t + H) X := fun x hx => (hu x hx).add measurable_const
  refine Finset.measurable_sum _ fun C hC => Measurable.mul
    (Finset.measurable_prod _ fun i hi => ht.bare _ _ _ ?_)
    (Finset.measurable_prod _ fun Y hy => h.eval ?_)
  · rw [← (mem_filter.mp hC).2]; exact mem_union_left _ (mem_sdiff.mp hi).1
  have hh := (mem_fams.mp (Volume.fat_info (mem_filter.mp hC).1).1).1 Y hy
  rintro z ⟨b,hb,hz⟩; exact ht z ⟨b,hh hb,hz⟩

lemma seed_line (he : P.A*ε ≤ 1) (hy : A.S.rg.size y ≤ 1) :
    UnitLine A.S.rg.h (fun i : Volume.Site a => fun φ => onSite A y (J.D.cov.C 0) φ i) := by
  intro i φ hp f hf
  let l := block 0 (rep i)
  let R := restrictSmooth A.S.rg.σ A.S.rg.hσ {l}
  let u := R φ
  let v := R f
  let V := BMS.potential (X := {l}) (hσ := A.S.rg.hσ) Set.univ
    (A.S.rg.input y).g (A.S.rg.input y).m (J.D.cov.C 0)
  have hV : StablePotential A.S.rg.h A.S.rg.t (D.center P.L ε) (blockRegion {l}) V := by
    unfold V
    rw [← potential_full]
    exact ((shell_est A J).stability {l} 0 (by simp [l,block]) (blockRegion {l})
      (region_meas _) (Set.Subset.refl _) _ _ (End.couplings A y hy he)).1
  have ht := A.trace_bound (X := {l}) (i := 0) (by simp [l,block])
  have hd : ContDiff ℝ 9 (fun u => Complex.exp (-V u)) :=
    (ht.potential_smooth MeasurableSet.univ _ _ _).neg.cexp
  have hh : along (fun ψ => onSite A y (J.D.cov.C 0) ψ i) φ f =
      fun t => Complex.exp (-V (u+t • v)) := by
    funext t
    have hv := Volume.bare_potential A.S.rg.hσ (NeZero.pos a) (hf.line hp t)
      (A.S.rg.gbar+y.1) y.2.1 (J.D.cov.C 0) l
    rw [show Volume.reduce a l.pos = i from Volume.reduce_rep i,map_add,map_smul,
      input_g A y,input_m A y] at hv
    exact hv
  dsimp only
  rw [hh]
  refine ⟨hd.comp (contDiff_const.add (contDiff_id.smul contDiff_const)),?_⟩
  have hv : directionNorm _ _ _ v ≤ A.S.rg.h :=
    directionNorm_restrict_le f (Volume.h_pos A).le (fun x hx => by
      rw [mem_singleton.mp hx]
      exact hf.2 _ (by rw [show Volume.reduce a l.pos = i from Volume.reduce_rep i]; simp))
  have hj := (diagonalJet_le_activityJet _ (Volume.h_pos A) hd u v hv (n := 9) le_rfl).trans
    (stableJet hV _)
  have hnon : 0 ≤ quarticOn (blockRegion {l}) u :=
    sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
  have hq := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (div_nonneg A.S.pos.le (by norm_num : (0:ℝ) ≤ 4))) hnon)
  refine (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 2)).mp
    (hj.trans (ENNReal.ofReal_le_ofReal ?_))
  rw [card_singleton,pow_one]
  exact mul_le_of_le_one_right zero_le_two hq

lemma seed_mass (h : UnitLine A.S.rg.h (fun i : Volume.Site a => fun φ => onSite A y c φ i))
    (w : Volume.Pol a ℝ) (hw : RootBound ((P.L:ℝ)^5) w 1)
    (hu : ∀ Y, JetBd A.S.rg.h P.κ Y (K Y) (w Y)) (B : Finset Blk) :
    Mass A P.κ (seed A y c K B 0) (price P.L B.card) := by
  refine ⟨unitCap w (project a B),Volume.unitCap_nonneg hw.nonneg _,?_,fun X => ?_⟩
  · exact (Volume.unit_total (one_le_pow₀ P.L1.le) hw zero_le_one _ univ).trans
      (price_le P.odd.pos (Volume.project_card_le ..))
  unfold seed
  simp only [add_zero]
  exact Volume.unit_jet h P.κp.le hw.nonneg hu (project a B) X

lemma seed_gain (h : UnitLine A.S.rg.h (fun i : Volume.Site a => fun φ => onSite A y c φ i))
    (w : Volume.Pol a ℝ) (hw : RootBound ((P.L:ℝ)^5) w b)
    (hu : ∀ Y, JetBd A.S.rg.h P.κ Y (K Y) (w Y)) (hb : b ∈ Set.Ioc (0:ℝ) 1) :
    Mass A P.κ (seed A y c K center 0 - singleUnit A y c a) (b * price P.L 1) := by
  have ht : RootBound ((P.L:ℝ)^5) (fun X => w X/b) 1 := by
    refine ⟨fun Y => div_nonneg (hw.nonneg Y) hb.1.le,fun i => ?_⟩
    simp only [Volume.rootSum,← mul_div_assoc,← Finset.sum_div]
    exact div_le_one_of_le₀ (hw.bound i) hb.1.le
  have hz : project a center = {0} := by
    simp only [center,project,image_singleton]
    congr 1
    funext i
    exact Int.cast_zero
  refine ⟨fun X => b * unitCap (fun Y => w Y/b) {0} X,fun X =>
    mul_nonneg hb.1.le (Volume.unitCap_nonneg ht.nonneg _ _),?_,fun X => ?_⟩
  · have hh := Volume.unit_total (one_le_pow₀ P.L1.le) ht zero_le_one {0} univ
    rw [card_singleton] at hh
    simpa only [mul_sum,mul_left_comm b] using! mul_le_mul_of_nonneg_left hh hb.1.le
  let I := (fat Adj X {0}).filter (fun S => {0} ∪ Polymer.U S = X ∧ S.Nonempty)
  have he : (seed A y c K center 0 - singleUnit A y c a) X = fun φ =>
      ∑ S ∈ I, (∏ i ∈ {0} \ Polymer.U S, onSite A y c φ i) * ∏ Y ∈ S, K Y φ := by
    funext φ
    simp only [Pi.sub_apply,seed,add_zero,hz,singleUnit,unitA_split,prod_singleton,atField]
    split_ifs <;> simp only [add_sub_cancel_left,zero_add,sub_zero] <;> congr!
  rw [he]
  dsimp only [unitCap]
  rw [mul_sum]
  have hi : I ⊆ (fat Adj X {0}).filter (fun S => {0} ∪ Polymer.U S = X) :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
  refine JetBd.mono (JetBd.sum I (B := fun S =>
    (2:ℝ)^({0} : Finset (Volume.Site a)).card * ∏ Y ∈ S, w Y) ?_) ?_
  · intro S hS
    obtain ⟨hf,he',_⟩ := mem_filter.mp hS
    have ht' := JetBd.prod S (mem_fams.mp (Volume.fat_info hf).1).2.2 (fun Y _ => hu Y)
    have hm := Volume.seed_mul (Volume.free_jet h P.κp.le ({0} \ Polymer.U S)) ht'
      (disjoint_left.mpr (fun _ hi => (mem_sdiff.mp hi).2))
    erw [show {0} \ Polymer.U S ∪ Polymer.U S = {0} ∪ Polymer.U S by ext; simp,he'] at hm
    exact hm.mono (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two
      (card_le_card sdiff_subset)) (prod_nonneg fun Y _ => hw.nonneg Y))
  have hpos := hb.1
  refine (sum_le_sum fun S hS => ?_).trans (sum_le_sum_of_subset_of_nonneg hi ?_)
  · have hne := (mem_filter.mp hS).2.2
    rw [prod_div_distrib,prod_const,mul_left_comm b,← mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [le_div_iff₀ (by positivity),mul_comm b]
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hb.1.le hb.2 hne.card_pos.ne')
      (prod_nonneg fun Y _ => hw.nonneg Y)
  · exact fun S _ _ => mul_nonneg hb.1.le (mul_nonneg (by positivity) (prod_nonneg fun Y _ =>
      div_nonneg (hw.nonneg Y) hb.1.le))

end
end ConformalQFT.Lattice.Bridge
