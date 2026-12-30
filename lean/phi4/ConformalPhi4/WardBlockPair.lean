import ConformalPhi4.WardFinal

/-! Split a symmetric integral by the one or two bare cells in its
support. Sharing a two-cell coefficient equally assigns its first
coordinate to the desired cell, including at the half-open faces. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal ComplexConjugate
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume BMS Dynamics Tiling Classical FSp
open BMS.Wick Dynamics.Frame
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m B C : ℝ} {A : D.Dynamics P ε}
  {U : PairPlan P} {F : Dynamics.Frame A g m C B} {ν : Law}
  {y : Blk} {X : Finset Blk} {n l r : ℕ} {f : Test}

open private connected_pair from ConformalPhi4.BMSExtractionGeometry

def collar (y : Blk) := (box y.pos 4).image (Blk.mk 0)

lemma collar_level (y : Blk) : Level (collar y) := by
  intro z hz
  obtain ⟨_,_,rfl⟩ := mem_image.mp hz
  rfl

lemma collar_self (hy : y.lev = 0) : y ∈ collar y :=
  mem_image.mpr ⟨y.pos,mem_box.mpr fun i => by simp,Blk.ext hy.symm rfl⟩

def homeCell (x : E3) := Blk.mk 0 (Volume.nearest (euclid x))

lemma home_iff (hy : y.lev = 0) (x : E3) : x ∈ cb y ↔ y = homeCell x := by
  constructor
  · intro h
    refine Blk.ext hy (funext fun i => ?_)
    change _ = ⌊x i + 1/2⌋
    exact (Int.floor_eq_iff.mpr ⟨by linarith [(h i).1],by linarith [(h i).2]⟩).symm
  rintro rfl i
  change (↑⌊x i + 1/2⌋ : ℝ) - 1/2 ≤ x i ∧ x i < (↑⌊x i + 1/2⌋ : ℝ) + 1/2
  constructor <;> linarith [Int.floor_le (x i+1/2),Int.lt_floor_add_one (x i+1/2)]

lemma tX_home (hX : Level X) (p : E3 × E3) :
    p ∈ tX X ↔ X = {homeCell p.1,homeCell p.2} := by
  constructor
  · rintro ⟨a,ha,b,hb,h₁,h₂,h⟩
    rw [← (home_iff (hX _ ha) _).mp h₁,← (home_iff (hX _ hb) _).mp h₂]
    exact Subset.antisymm (fun z hz => by simpa using h z hz)
      (insert_subset ha (singleton_subset_iff.mpr hb))
  rintro rfl
  exact ⟨_,mem_insert_self ..,_,mem_insert_of_mem (mem_singleton_self _),
    (home_iff rfl _).mpr rfl,(home_iff rfl _).mpr rfl,fun z hz => by simpa using hz⟩

def pairWeight (D : DCutoff) (y : Blk) (p : E3 × E3) :=
  (Prod.fst ⁻¹' cb y).indicator (fun q : E3 × E3 => halfShell D (q.1-q.2)) p

lemma half_sym (D : DCutoff) (x z : E3) : halfShell D (x-z) = halfShell D (z-x) := by
  rw [halfShell,halfShell,D.shell_eq,D.shell_eq,← neg_sub,map_neg]
  exact congrArg (· / 2) (D.u_invariant (LinearIsometryEquiv.neg ℝ) (euclid (z-x)))

lemma home_poly (P : Plan N) {p : E3 × E3} (h : halfShell D (p.1-p.2) ≠ 0) :
    IsPoly P.L 0 {homeCell p.1,homeCell p.2} := by
  have hn : ‖euclid p.1-euclid p.2‖ < 1 := by
    rw [← map_sub]
    exact lt_of_not_ge fun hh => h (by rw [halfShell,D.shell_eq,D.u_support _ hh,zero_div])
  exact ⟨connected_pair (near_sites P _ _ hn),by simp [homeCell]⟩

def cellCompact (X : Finset Blk) := ⋃ i ∈ X, cube i.pos

lemma compact_cells (X : Finset Blk) : IsCompact (cellCompact X) :=
  X.finite_toSet.isCompact_biUnion fun _ _ => cube_compact _

lemma compact_pair {p : E3 × E3} (hp : p ∈ tX X) :
    p ∈ cellCompact X ×ˢ cellCompact X := by
  obtain ⟨i,hi,j,hj,h₁,h₂,_⟩ := hp
  exact ⟨Set.mem_biUnion hi (cb_sub_cube h₁),Set.mem_biUnion hj (cb_sub_cube h₂)⟩

lemma pairWeight_meas (D : DCutoff) (y : Blk) : Measurable (pairWeight D y) :=
  ((((sm_cont D.shell).comp (continuous_fst.sub continuous_snd)).div_const _).measurable.indicator
    (measurable_fst (cb_meas y)))

lemma pairWeight_int (P : Plan N) (D : DCutoff) (hy : y.lev = 0)
    {H : E3 × E3 → ℝ} (hh : Continuous H) :
    Integrable (fun p => pairWeight D y p * H p) := by
  let s := Prod.fst ⁻¹' cb y ∩ (cellCompact (collar y) ×ˢ cellCompact (collar y))
  let v := fun p : E3 × E3 => halfShell D (p.1-p.2) * H p
  have hv : Continuous v := (((sm_cont D.shell).comp (continuous_fst.sub continuous_snd)).div_const _).mul hh
  have he : (fun p => pairWeight D y p * H p) = s.indicator v := by
    funext p
    by_cases ha : p.1 ∈ cb y
    swap
    · rw [pairWeight,Set.indicator_of_notMem (show p ∉ Prod.fst ⁻¹' cb y from ha),
        zero_mul,Set.indicator_of_notMem (show p ∉ s from fun h => ha h.1)]
    rw [pairWeight,Set.indicator_of_mem (show p ∈ Prod.fst ⁻¹' cb y from ha)]
    by_cases hn : halfShell D (p.1-p.2) = 0
    · simp [v,Set.indicator,hn]
    have ht := home_poly P hn
    have hu := pair_region P.odd.pos y ht ((home_iff hy _).mp ha ▸ mem_insert_self ..) card_le_two
    have h₁ : p ∈ s := ⟨ha,Set.mem_biUnion (hu (mem_insert_self ..))
      (cb_sub_cube ((home_iff rfl _).mpr rfl)),Set.mem_biUnion
      (hu (mem_insert_of_mem (mem_singleton_self _))) (cb_sub_cube ((home_iff rfl _).mpr rfl))⟩
    rw [Set.indicator_of_mem h₁]
  rw [he]
  have hc := compact_cells (collar y)
  exact (hv.continuousOn.integrableOn_compact (hc.prod hc)).mono_set
    (Set.inter_subset_right (s := Prod.fst ⁻¹' cb y)) |>.integrable_indicator
      ((measurable_fst (cb_meas y)).inter (hc.prod hc).measurableSet)

lemma pairWeight_integrable (P : Plan N) (D : DCutoff) (hy : y.lev = 0) :
    Integrable (pairWeight D y) := by
  simpa using pairWeight_int P D hy (continuous_const (y := (1:ℝ)))

def weightShare (L : ℕ) (y : Blk) (X : Finset Blk) (t : ℝ) :=
  if y ∈ X ∧ IsPoly L 0 X then (X.card:ℝ)⁻¹ * t else 0

lemma weightShare_sym (y : Blk) (a b : Blk) (hp : IsPoly P.L 0 {a,b}) (v : ℝ) :
    weightShare P.L y {a,b} v = ((if y = a then v else 0)+(if y = b then v else 0))/2 := by
  by_cases h : a = b
  · subst b; simp only [insert_eq_of_mem (mem_singleton_self a)] at hp; by_cases e : y = a <;> simp [weightShare,e,hp]
  have hc : ({a,b} : Finset Blk).card = 2 := by simp [h]
  by_cases e : y = a
  · subst y; simp [weightShare,hp,hc,h]; ring
  by_cases e' : y = b
  · subst y; simp [weightShare,hp,hc,e]; ring
  simp [weightShare,e,e']

lemma pair_partition (P : Plan N) (D : DCutoff) (hy : y.lev = 0)
    {H : E3 × E3 → ℝ} (hh : Continuous H) (hs : ∀ p, H p.swap = H p) :
    (∑ X ∈ (collar y).powerset, weightShare P.L y X
      (∫ p in tX X, halfShell D (p.1-p.2) * H p)) =
        ∫ p, pairWeight D y p * H p := by
  let v := fun p : E3 × E3 => halfShell D (p.1-p.2) * H p
  let w := fun X : Finset Blk => (tX X).indicator (fun p => weightShare P.L y X (v p))
  have hv : Continuous v := (((sm_cont D.shell).comp (continuous_fst.sub continuous_snd)).div_const _).mul hh
  have hi (X : Finset Blk) : IntegrableOn v (tX X) :=
    (hv.continuousOn.integrableOn_compact ((compact_cells X).prod (compact_cells X))).mono_set
      (fun _ => compact_pair)
  have hw (X : Finset Blk) : Integrable (w X) := by
    refine (integrable_indicator_iff (tX_meas X)).mpr ?_
    unfold weightShare
    split_ifs
    · exact (hi X).const_mul _
    simp
  have he (X : Finset Blk) :
      weightShare P.L y X (∫ p, (tX X).indicator v p) = ∫ p, w X p := by
    unfold w
    rw [integral_indicator (tX_meas X),integral_indicator (tX_meas X)]
    unfold weightShare; split_ifs <;> simp [integral_const_mul]
  have hsum : ∀ p, (∑ X ∈ (collar y).powerset, w X p) =
      (pairWeight D y p * H p + pairWeight D y p.swap * H p.swap)/2 := by
    intro p
    let Y := ({homeCell p.1,homeCell p.2} : Finset Blk)
    have off (X) (hX : X ∈ (collar y).powerset) (hn : X ≠ Y) : w X p = 0 := by
      have hl : Level X := fun i hi => collar_level y _ (mem_powerset.mp hX hi)
      exact Set.indicator_of_notMem (mt (tX_home hl p).mp hn) _
    have e : w Y p = weightShare P.L y Y (v p) :=
      Set.indicator_of_mem ((tX_home (by simp [Level,homeCell]) p).mpr rfl) _
    rw [sum_eq_single Y off ?_,e]
    · by_cases hn : halfShell D (p.1-p.2) = 0
      · simp [weightShare,v,pairWeight,Set.indicator,half_sym D p.2 p.1,hn]
      rw [weightShare_sym y _ _ (home_poly P hn)]
      simp only [pairWeight,Set.indicator,Set.mem_preimage,Prod.fst_swap,Prod.snd_swap,
        home_iff hy,hs p,half_sym D p.2 p.1,v,ite_mul,zero_mul]
    intro hn
    rw [e,weightShare]
    split
    · next h => exact False.elim (hn (mem_powerset.mpr
        (pair_region P.odd.pos y h.2 h.1 card_le_two)))
    rfl
  have hi' := sym_integral (pairWeight_int P D hy hh) hsum
  refine Eq.trans ?_ hi'.2
  rw [integral_finsetSum _ (fun i _ => hw i)]
  exact sum_congr rfl fun X _ => (by rw [← he,integral_indicator (tX_meas X)])

end
end ConformalPhi4.Limit
