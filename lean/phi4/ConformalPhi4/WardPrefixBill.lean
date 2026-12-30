import ConformalPhi4.WardPrefixChange

/-! Combining a genuine collision with the simultaneous scalar
subtraction retains the entire source region for future steps. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
namespace Frame
open EndPoint
variable (F : Frame A g m C B) {n i : ℕ}
variable (I : EndPoint.Input A g m) (cuts : Cuts A g m) (h : Normalized A g m)
  (room : Room P B ε)
open Initial Volume 
open scoped SchwartzMap
variable {j : E3 → ℝ} {U : PairPlan P} (hu : U.Ready D ε) (hs : U.src.Small ε)
  {T K : ℝ} (hT : 0 ≤ T)
  (hK : runPrice P (sourceBound U.src T) T ≤ K)
open BoxStep
variable {l : ℕ} {K₀ K₂ : ℝ} (ops : LinearSteps A g m K₀ K₂ C B)
  (hj : Ward1.BC j) (ht : mass j ≤ T)
  (hε : EndPoint.Small P ε) (hl : Limits A g m) (hy : y.lev = 0)
variable {r : ℕ} {w : Family A} {a b d : ℝ}
    (hw : Volume.Input A (2*P.κ) (regionAt P.L (blocks r) i) w)
    (hr : RealData (values w)) (ha : 0 ≤ a)
    (hb : Volume.large A 0 0 (2*P.κ) (values w) ≤ ENNReal.ofReal a)
    (hp : Located (regionAt P.L (blocks r) i) j)
    (laws : PrefixLaws A g m)
variable (E : Operators A g m C B k y) {α J : ℝ}
  {v : RealAt A y} {v' : RealAt A (parentMark P.L y)}
  (he : (E.free v.val).val = v'.val.val + α • unitMark A g m (k+1) {parentMark P.L y})
variable (hs' : D.BulkSpare P 10 ε) (hv : Anchored.size v.val ≤ b)
    (hα : |α| ≤ J*b) (hJ : 0 ≤ J)
    (hg : d = 0 ∨ BlockGap (cover P.L (regionAt P.L (blocks r) i)) (cover P.L {y}) d)

def collisionPrice (U : PairPlan P) (T J : ℝ) :=
  U.rate T + J * fillPrice P {Δ₀} * stepPrice U T

lemma collisionPrice_pos (U : PairPlan P) (T : ℝ) (hJ : 0 ≤ J) :
    0 < collisionPrice U T J := add_pos_of_pos_of_nonneg (U.rate_pos T)
      (mul_nonneg (mul_nonneg hJ (fill_pos _ _).le) (step_pos _ _).le)

lemma diff_mark {D₀ : Finset Blk} {u z : A.RealV} (hu : AtMark A 0 D₀ u.val.val)
    (hz : AtMark A 0 D₀ z.val.val) (a : ℝ) :
    AtMark A 0 D₀ (u-a • z).val.val := by
  have h := Anchored.spec (u-a • z).val
  refine ⟨h.support,fun X hx φ => ?_,h.regular⟩
  change u.val.val X φ - a • z.val.val X φ = 0
  rw [hu.2.1 _ hx,hz.2.1 _ hx,smul_zero,sub_zero]

include F hu ht hy hw hr ha hb hp hv hg in
lemma prefix_merge (k : ℕ) :
    ∃ z : A.RealV, z.val.val = merged A g m k j (values w) v.val.val ∧
      AtMark A 0 (regionAt P.L (blocks r) (i+1)) z.val.val ∧
      Anchored.size z.val ≤ U.rate T * (2:ℝ)^(-d/2) * a * b := by
  have he : values (A.representative v.val) = v.val.val := rep_eq _
  have hv' : Volume.large A 0 0 (2*P.κ) (values (A.representative v.val)) ≤ ENNReal.ofReal b := by
    rw [he]
    exact (large_double (Or.inl rfl)).trans
      ((Anchored.size_eq v.val).symm.trans_le (ENNReal.ofReal_le_ofReal hv))
  have h₀ : RealData (values (A.representative v.val)) := by rw [he]; exact v.property
  have hb' := (apply_nonneg _ _).trans hv
  obtain ⟨hr',⟨u,hu',hm⟩,_,hf⟩ := F.early_merge hu hw hr ha hb (source_input hy v.val) h₀
    hp.1 ht hg hb' hv' k
  have hm' := hm.2.1
  rw [hu',he] at hm'
  rw [he] at hf hr'
  have hc := U.rate_pos T
  have hn : 0 ≤ U.rate T * (2:ℝ)^(-d/2) * a * b := by positivity
  obtain ⟨z,hz,hz',_⟩ := real_vector hn hn hm' (central_block P r (i+1)) hr' hf
    ((PairPlan.mixed_le hu.mode _).trans hf)
  exact ⟨z,hz,by rw [hz]; exact hm',hz'⟩

include F I hu hs hT ops ht hε hl hy hw hr ha hb hp laws he hs' hv hα hJ hg in
theorem prefix_bill (l : ℕ) :
    ∃ z : A.RealV, AtMark A 0 (regionAt P.L (blocks r) (i+1)) z.val.val ∧
      Anchored.size z.val ≤ collisionPrice U T J * (2:ℝ)^(-d/2) * a * b ∧
      earlyDelta A g m k l j (values w) v v' α =
        result A g m (k+1) l (nextSource P.L (scalingDimension ε) j) z := by
  have hx : Δ₀ ∈ nextRegion P.L (regionAt P.L (blocks r) i) := by
    rw [← regionAt_succ]; exact central_block P r (i+1)
  obtain ⟨W,hW,hm,hsp⟩ := F.advance_bound hu ht hw hr ha hb hp k hx
  obtain ⟨q,hq,hq',hq₀⟩ := F.prefix_merge hu ht hy hw hr ha hb hp hv hg k
  have hg' : d = 0 ∨ BlockGap (cover P.L {Δ₀}) (cover P.L {y}) d :=
    hg.imp_right fun h x hx => h x ((image_mono (up (L := P.L))
      (singleton_subset_iff.mpr (central_block P r i))) hx)
  have hh := reverse_gap (gap_move hg' (z := parentMark P.L y) rfl)
  have hB := Wick.single_poly P.L (show (parentMark P.L y).lev = 0 from rfl)
  obtain ⟨t,ht₀,ht₁,_⟩ := collect_spare F.critical (y := Δ₀) rfl hB F.small F.units hh
    W hsp hsp.even (mem_union_right _ (mem_singleton_self Δ₀)) (k+1)
  have ht₂ : AtMark A 0 (nextRegion P.L (regionAt P.L (blocks r) i)) t.val.val := by
    rw [ht₀]; exact F.contact_input rfl (k+1) hm
  rw [← regionAt_succ] at ht₂
  refine ⟨q-α • t,diff_mark hq' ht₂ _,?_,F.prefix_delta I hu hs hT ops ht hε hl hw hp laws E he
    hs' l W q t hW hm hq ht₀⟩
  rw [Submodule.coe_sub,Submodule.coe_smul_of_tower,sub_eq_add_neg]
  refine (map_add_le_add Anchored.size _ _).trans ?_
  rw [map_neg_eq_map,map_smul_eq_mul,Real.norm_eq_abs]
  have hb' := (apply_nonneg _ _).trans hv
  have hprice : fillPrice P {parentMark P.L y} = fillPrice P {Δ₀} := by simp [fillPrice]
  rw [hprice] at ht₁
  exact (add_le_add hq₀ (mul_le_mul hα ht₁ (apply_nonneg _ _) (mul_nonneg hJ hb'))).trans_eq
    (by unfold collisionPrice; ring)

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
