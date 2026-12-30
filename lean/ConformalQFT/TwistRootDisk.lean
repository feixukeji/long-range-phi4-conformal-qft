import ConformalQFT.TwistRootExtract
import ConformalQFT.TwistRootFine

/-! The extraction parameters are transported through the lift pinned at
each charged site. Only the field and its direction have to cross seams. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (upper rep block reduce_rep project small Slice shiftBlock reg along)
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
attribute [local irreducible] System.run Shell.covariance meshPotential meshExtract Volume.lifted
local instance (priority := high) rootDiskEq (n : ℕ) : DecidableEq (Volume.Site n) :=
  Classical.typeDecidableEq _

variable {a : ℕ} {h κ R : ℝ} (S : System) (g m : ℝ) (k : ℕ)

abbrev scaledMass := scalePower S.L (d S) 2 * (S.run g m k).m

def baseLog (φ : Sm) (i : Volume.Site a) :=
  -meshPotential (depth S k*S.L) ∅ (coupling S g m k) (scaledMass S g m k) (C S (k+1) 0)
    (restrictSmooth 6 (by decide) {upper rep i} φ)

def perturb (l : Blk) (z : Finset Blk → ℂ) (ψ : Patch {l}) :=
  Complex.exp (-meshPotential (depth S k*S.L) ∅ (coupling S g m k)
    (scaledMass S g m k) (C S (k+1) 0) ψ +
      ∑ W ∈ sm S.L l, z W * counter S g m k W l ψ)

lemma perturb_smooth (l : Blk) (z : Finset Blk → ℂ) :
    ContDiff ℝ 9 (perturb S g m k l z) := by
  have hm : Odd (depth S k*S.L) := S.odd.pow.mul S.odd
  unfold perturb
  exact ((contDiff_infty.mp (potential_smooth hm (by decide : 4 ≤ 6) ∅ _ _ _) 9).neg.add
    (ContDiff.sum fun W _ => contDiff_const.mul (counter_reg S g m k W l).smooth)).cexp

variable {S g m} [NeZero a] (ha : 29 ≤ a)
    (ht : ∀ z : Site, MeasurePreserving (shiftSmooth (Volume.offset z)) (S.P k) (S.P k))
    (hu : S.Tuned g m)
include ha ht hu

lemma shift_eq (i : Volume.Site a) (z : Finset (Volume.Site a) → ℂ)
    {φ : Sm} (hp : twistedField a φ) :
    shiftBlock a (baseLog S g m k) (counterLog S g m k) z φ i =
      perturb S g m k (upper rep i) (z ∘ project a)
        (restrictSmooth 6 (by decide) {upper rep i} φ) := by
  let l := upper rep i
  have hi : Volume.residue a l = i := reduce_rep i
  have hh := Volume.small_prod ha S.odd.pos l
    (fun W => Complex.exp (z W * counterLog S g m k φ W i))
  rw [hi] at hh
  rw [shiftBlock,perturb,Complex.exp_add,Complex.exp_add,Complex.exp_sum,Complex.exp_sum]
  refine congrArg (Complex.exp (baseLog S g m k φ i) * ·) ?_
  refine Eq.trans ?_ (hh.symm.trans ?_)
  · congr!
  refine prod_congr rfl fun W hw => ?_
  have he := full_lift k ha ht hu hp (x := l) rfl hw
  simp only [Slice.blockF,hi,slice,Pi.sub_apply,add_sub_cancel] at he
  rw [counterLog,he]; rfl

theorem disk (hh : 0 < h) (hst : Counterterm.Stable (hσ := (by decide : 2 ≤ 6))
    10 (depth S k*S.L) S.L false h κ R (coupling S g m k) (scaledMass S g m k)
    (C S (k+1) 0) (counter S g m k)) :
    Disk (a := a) h κ R (baseLog S g m k) (counterLog S g m k) := by
  refine ⟨?_,?_,?_⟩
  · intro φ f i
    unfold baseLog
    simp only [map_add,map_smul]
    have hm : Odd (depth S k*S.L) := S.odd.pow.mul S.odd
    exact (contDiff_infty.mp (potential_smooth hm (by decide : 4 ≤ 6) ∅ _ _ _) 9).neg.comp
      (contDiff_const.add (contDiff_id.smul contDiff_const))
  · intro φ f W i
    obtain ⟨U,hU⟩ := counter_reg S g m k (Volume.lifted 1 (rep i) W) (block 1 (rep i))
    exact Volume.regular_path ⟨BMS.Order.nine U,hU⟩ φ f
  intro z hz i
  let l := upper rep i
  let w := z ∘ project a
  have hw (W) (hW : W ∈ sm S.L l) : ‖w W‖ ≤ 2*R := by
    obtain ⟨hp,hn,_⟩ := (mem_sm_iff S.odd.pos).mp hW
    exact hz _ (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
      Volume.projected_conn S.odd.pos hp,(Volume.project_card_le _ _).trans hn⟩)
  let T := restrictSmooth 6 (by decide) {l}
  have hb (x) : BMS.Order.fieldJet 10 h (perturb S g m k l w) x ≤
      ENNReal.ofReal (4 * largeReg κ x) :=
    BMS.Order.Extract.charge_le.mp (hst l rfl w hw) x (by simp)
  intro φ hp f hf
  have he : along (fun ψ => shiftBlock a (baseLog S g m k) (counterLog S g m k) z ψ i) φ f =
      fun t => perturb S g m k l w (T φ + t • T f) := by
    funext t
    rw [along,shift_eq k ha ht hu i z (hf.line hp t),map_add,map_smul]
  have hd : directionNorm 6 (by decide) {l} (T f) ≤ h := by
    refine directionNorm_restrict_le f hh.le ?_
    intro x hx
    rw [mem_singleton.mp hx]
    exact hf.2 (rep i) (by simp)
  rw [he]
  have hs := perturb_smooth S g m k l w
  refine ⟨hs.comp (contDiff_const.add (contDiff_id.smul contDiff_const)),?_⟩
  have hj := (diagonal_ten hh hs (T φ) (T f) hd).trans (hb (T φ))
  unfold T at hj
  rw [largeReg_restrictSmooth,prod_singleton] at hj
  rw [reg,prod_singleton]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num : (0:ℝ) ≤ 4)
    (Real.exp_pos _).le)).mp hj

lemma vacuum_inv (hb : ∀ l : Blk, l.lev = 1 →
    ‖∑ W ∈ sm S.L l, localZero S g m k W l‖ ≤ Real.log 2) (i : Volume.Site a) :
    ‖((slice S g m k a 0).vac i)⁻¹‖ ≤ 2 := by
  have hv := (slice S g m k a 0).blockE_eq (f := rep) reduce_rep S.odd ha i
  have he := block_e (a := a) k ha ht hu 0 (x := upper rep i) rfl
  rw [← hv,he,← Complex.exp_neg,Complex.norm_exp]
  exact (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans
    ((norm_neg _).le.trans (hb _ rfl)))).trans_eq (Real.exp_log (by norm_num))

end
end ConformalQFT.Lattice.Mesh.Quotient
