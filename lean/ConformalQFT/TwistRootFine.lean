import ConformalQFT.TwistRootAverage
import ConformalQFT.TwistRootLocal

/-! The two one-block factors of the fine torus slice. We use the lift
at the parent of a site to express the difference in the joint norm. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (Mode lower rep reduce_rep children down parent Slice)
open JetN
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6400
attribute [local irreducible] System.run Shell.covariance meshPotential

variable {a : ℕ} [NeZero a] (S : System) (g m : ℝ) (k : ℕ)
    {φ f ζ : Sm} {h κ p : ℝ} {X : Finset (Volume.Site a)}

def baseWeight (l : Blk) (x : Patch {l}) :=
  Complex.exp (-meshPotential (depth S k) ∅ (S.run g m k).g (S.run g m k).m (b S k) x)

def changeWeight (l : Blk) (z x : Patch {l}) :=
  localDifference (depth S k) (S.run g m k).g (S.run g m k).m (C S k 0) (b S k) z x

lemma change_smooth (l : Blk) (z : Patch {l}) : ContDiff ℝ 9 (changeWeight S g m k l z) := by
  have h := (single_reg (hσ := by decide) 9 (M := depth S k) S.odd.pow (by decide : 4 ≤ 6)
    (S.run g m k).g (S.run g m k).m (C S k 0) (b S k) 1 z).smooth
  have he : Mesh.single (depth S k) (S.run g m k).g (S.run g m k).m (C S k 0) (b S k) 1 z =
      changeWeight S g m k l z := funext fun x => single_one ..
  rw [he] at h
  exact h

lemma diagonal_ten {Y : Finset Blk} {u : Patch Y → ℂ} (hh : 0 < h)
    (hu : ContDiff ℝ 9 u) (x y : Patch Y) (hy : directionNorm 6 (by decide) Y y ≤ h) :
    ENNReal.ofReal (Jn 9 (fun s => u (x + s • y)) 0) ≤ BMS.Order.fieldJet 10 h u x :=
  (diagonalJet_le_activityJet _ hh hu x y hy le_rfl).trans
    (sum_le_sum_of_subset (range_mono (by decide : 9+1 ≤ 10+1)))

variable [NeZero S.L]

lemma fine_direction (he : S.ε ∈ Set.Ioc (0:ℝ) (1/5)) (hh : 0 < h)
    (hf : Direction h X f) {x : Volume.Site (a*S.L)} (hx : parent a S.L x ∈ X) :
    directionNorm 6 (by decide) {lower S.L rep x}
      (restrictSmooth 6 (by decide) _ (down S.L S.ε f)) ≤ h := by
  refine directionNorm_restrict_le _ hh.le ?_
  intro y hy
  rw [mem_singleton.mp hy]
  apply (hf.down S.odd he).2
  change Volume.residue (a*S.L) (lower S.L rep x) ∈ children S.L X
  rw [Volume.residue_lower reduce_rep]
  exact Volume.mem_child_chart.mpr hx

lemma p_jet (he : S.ε ∈ Set.Ioc (0:ℝ) (1/5)) (hh : 0 < h) (hp : 0 ≤ p)
    (hb : ∀ l, BMS.Order.jointNorm 10 h κ (fluctuationStrength S.L S.ε κ)
      (changeWeight S g m k l) ≤ ENNReal.ofReal p)
    (hφ : twistedField a φ) (hf : Direction h X f) (hz : twistedField (↑(a*S.L):ℝ) ζ)
    {x : Volume.Site (a*S.L)} (hx : parent a S.L x ∈ X) :
    let H := fun t : ℝ => (slice S g m k a (φ+t • f)).p x ζ
    ContDiff ℝ 9 H ∧ Jn 9 H 0 ≤ p * Mode.joint.reg 6 κ (fluctuationStrength S.L S.ε κ)
      (down S.L S.ε φ) ζ (lower S.L rep x) := by
  intro H
  let l := lower S.L rep x
  let R := restrictSmooth 6 (by decide) {l}
  let z := R ζ
  let u := R (down S.L S.ε φ)
  let v := R (down S.L S.ε f)
  have hi : Volume.Lift {parent a S.L x} rep := by
    refine ⟨fun _ _ => reduce_rep _,?_⟩
    intro i hi j hj _
    rw [mem_singleton.mp hi,mem_singleton.mp hj]
    exact ConformalPhi4.Lattice.touch_refl _
  have heq : H = fun t => changeWeight S g m k l z (u + t • v) := by
    funext t
    rw [Nat.cast_mul] at hz
    refine ((copy_p g m k hi (hf.line hφ t) x (mem_singleton_self _)).1 ζ hz).trans ?_
    rw [wholeP,Volume.down_line,map_add,map_smul]
    rfl
  rw [heq]
  have hd := change_smooth S g m k l z
  refine ⟨hd.comp (contDiff_const.add (contDiff_id.smul contDiff_const)),?_⟩
  let α := fluctuationStrength S.L S.ε κ
  have hq : BMS.Order.fieldJet 10 h (changeWeight S g m k l z) u /
      ENNReal.ofReal (jointReg κ α z u) ≤ ENNReal.ofReal p :=
    (le_iSup_of_le z (le_iSup_of_le u le_rfl) : _ ≤ BMS.Order.jointNorm 10 h κ α
      (changeWeight S g m k l)).trans (hb l)
  have hr : jointReg κ α z u = Mode.joint.reg 6 κ α (down S.L S.ε φ) ζ l := by
    unfold z u R
    rw [jointReg,← map_add,largeReg_restrictSmooth,largeReg_restrictSmooth,Volume.fluct_prod]
    simp only [prod_singleton]; rfl
  rw [hr] at hq
  have h₁ := diagonal_ten hh hd u v (fine_direction S he hh hf hx)
  have h₂ := h₁.trans ((ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (Mode.reg_pos ..)).ne'
    ENNReal.ofReal_ne_top).mp hq)
  rw [← ENNReal.ofReal_mul hp] at h₂
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hp (Mode.reg_pos ..).le)).mp h₂

lemma v_jet (he : S.ε ∈ Set.Ioc (0:ℝ) (1/5)) (hh : 0 < h)
    (hb : ∀ l u, BMS.Order.fieldJet 10 h (baseWeight S g m k l) u ≤ ENNReal.ofReal 2)
    (hφ : twistedField a φ) (hf : Direction h X f)
    {x : Volume.Site (a*S.L)} (hx : parent a S.L x ∈ X) :
    let H := fun t : ℝ => (slice S g m k a (φ+t • f)).v x
    ContDiff ℝ 9 H ∧ Jn 9 H 0 ≤ 2 := by
  intro H
  let l := lower S.L rep x
  let R := restrictSmooth 6 (by decide) {l}
  let u := R (down S.L S.ε φ)
  let v := R (down S.L S.ε f)
  have heq : H = fun t => baseWeight S g m k l (u + t • v) := by
    funext t
    have h := block_v S g m k (hf.line hφ t) l
    rw [Slice.blockV,show Volume.residue (a*S.L) l = x from Volume.residue_lower reduce_rep x,
      blockWeight,Volume.down_line,map_add,map_smul] at h
    exact h
  rw [heq]
  have hd : ContDiff ℝ 9 (baseWeight S g m k l) :=
    (potential_reg 9 (M := depth S k) S.odd.pow (by decide : 4 ≤ 6) ∅ _ _ _).neg.exp.smooth
  exact ⟨hd.comp (contDiff_const.add (contDiff_id.smul contDiff_const)),
    (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 2)).mp
      ((diagonal_ten hh hd u v (fine_direction S he hh hf hx)).trans (hb l u))⟩

lemma v_product (he : S.ε ∈ Set.Ioc (0:ℝ) (1/5)) (hh : 0 < h)
    (hb : ∀ l u, BMS.Order.fieldJet 10 h (baseWeight S g m k l) u ≤ ENNReal.ofReal 2)
    (hφ : twistedField a φ) (hf : Direction h X f)
    (I : Finset (Volume.Site (a*S.L))) (hi : ∀ x ∈ I, parent a S.L x ∈ X) :
    let F := fun t : ℝ => Extraction.wt (slice S g m k a (φ+t • f)).v I
    ContDiff ℝ 9 F ∧ Jn 9 F 0 ≤ 2^I.card := by
  have hv (x) (hx : x ∈ I) := v_jet S g m k he hh hb hφ hf (hi x hx)
  let v := fun x (t : ℝ) => (slice S g m k a (φ+t • f)).v x
  have ht : ∀ x ∈ I, ContDiff ℝ 9 (v x) := fun x hx => (hv x hx).1
  refine ⟨contDiff_prod ht,(Jn_prod_le I ht 0).trans ?_⟩
  rw [← prod_const]
  exact prod_le_prod (fun _ _ => Jn_nonneg ..) (fun x hx => (hv x hx).2)

end
end ConformalQFT.Lattice.Mesh.Quotient
