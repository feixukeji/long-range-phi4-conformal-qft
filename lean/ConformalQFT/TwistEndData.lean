import ConformalQFT.TwistedNoise
import ConformalQFT.MeshPotential
import ConformalPhi4.Volume.Growth
import ConformalPhi4.Volume.Unfold

/-! The terminal law, its block norm and the two finite gas polynomials. -/
namespace ConformalQFT.Lattice.Mesh.End
open MeasureTheory Set ConformalPhi4 Flow Flow.FC Tiling BMS Classical
open scoped SchwartzMap
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200

def law {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (F : ℝ → ℝ) (s : ℝ) {q H : ℕ} (hq : Odd q) (hH : Odd H) :=
  twistedNoise hs (hq.mul hH) (H:ℝ)⁻¹ (lastCov F s q H)

def blocks (q : ℕ) [NeZero q] :=
  (Finset.univ : Finset (Volume.Site q)).image (Volume.block 0 ∘ Volume.rep)

def weight {q : ℕ} (H : ℕ) (g m c : ℝ) (φ : Sm) (i : Volume.Site q) :=
  Complex.exp (-meshPotential H ∅ g m c
    (restrictSmooth 6 (by decide) {Volume.block 0 (Volume.rep i)} φ))

def evalA {q : ℕ} (U : Volume.Activities q) (φ : Sm) := fun X => U X φ

def size {q : ℕ} (κ b : ℝ) (U : Volume.Activities q) :=
  (∀ X, Measurable (U X)) ∧ ∀ X φ, twistedField q φ → ‖U X φ‖ ≤ b * Volume.reg κ X φ

def read {q : ℕ} [NeZero q] (H : ℕ) (g m c : ℝ) (U : Volume.Activities q) (φ : Sm) :=
  Volume.Z (weight (q := q) H g m c φ) (evalA U φ)

def insertion {q : ℕ} [NeZero q] (H : ℕ) (g m c : ℝ)
    (U W : Volume.Activities q) (φ : Sm) :=
  Volume.Marked (weight (q := q) H g m c φ) (evalA U φ) (evalA W φ)

variable {q H : ℕ} {K : 𝓢(ℝ,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0) (F : ℝ → ℝ) (s : ℝ) (hq : Odd q) (hH : Odd H)

instance law_prob : IsProbabilityMeasure (law hs F s hq hH) := by
  unfold law
  infer_instance

lemma law_twisted : ∀ᵐ φ ∂law hs F s hq hH, twistedField q φ := by
  have hp : 0 < (H:ℝ) := by exact_mod_cast hH.pos
  exact noise_twisted hs (hq.mul hH) (inv_pos.mpr hp)
    (by rw [Nat.cast_mul,mul_left_comm,inv_mul_cancel₀ hp.ne',mul_one]) _

def radius (q : ℕ) [NeZero q] (φ : Sm) := ‖restrictSmooth 6 (by decide) (blocks q) φ‖

attribute [local instance] BMS.regBlockMeas BMS.regBlockBorel BMS.regBlockCountable

lemma radius_meas (q : ℕ) [NeZero q] : Measurable (radius q) := by
  exact (restrictSmooth_measurable 6 (by decide) (blocks q)).norm

lemma radius_nn (q : ℕ) [NeZero q] (φ : Sm) : 0 ≤ radius q φ := norm_nonneg _

lemma mem_blocks [NeZero q] (i : Volume.Site q) :
    Volume.block 0 (Volume.rep i) ∈ blocks q :=
  Finset.mem_image_of_mem (Volume.block 0 ∘ Volume.rep) (Finset.mem_univ i)

lemma reg_le [NeZero q] {κ : ℝ} (hκ : 0 ≤ κ) (X : Finset (Volume.Site q)) (φ : Sm) :
    Volume.reg κ X φ ≤ Real.exp (κ * radius q φ ^ 2) := by
  have hi : Function.Injective (Volume.block 0 ∘ (Volume.rep (a := q))) := by
    intro i j he
    simpa only [Volume.reduce_rep] using congrArg (Volume.reduce q) (show
      Volume.rep i = Volume.rep j from congrArg Blk.pos he)
  let ψ := restrictSmooth 6 (by decide) (blocks q) φ
  have h : Volume.reg κ (Finset.univ : Finset (Volume.Site q)) φ = largeReg κ ψ := by
    rw [largeReg_restrictSmooth,blocks,Finset.prod_image hi.injOn]
    rfl
  refine (Volume.reg_mono hκ (Finset.subset_univ X) φ).trans ?_
  rw [h,largeReg,Real.exp_le_exp]
  refine mul_le_mul_of_nonneg_left ?_ hκ
  change gradientEnergy ψ ≤ ‖ψ.val‖^2
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun a _ => ?_
  split
  · exact sq_nonneg _
  · exact le_rfl

theorem source_bound {q : ℕ} [NeZero q] :
    ∃ D > (0:ℝ), ∀ φ, twistedField q φ → ∀ x : R3,
      |DCutoff.eval φ x| ≤ D * ‖restrictSmooth 6 (by decide) (blocks q) φ‖ := by
  obtain ⟨D,hD,hb⟩ := trace_bound_uniform (X := blocks q) (hσ := by decide) (by decide : 4 ≤ 6)
  refine ⟨D+1,by positivity,fun φ hφ x => ?_⟩
  let i := Volume.reduce q (Volume.nearest x)
  let l : ↥(blocks q) := ⟨_,mem_blocks i⟩
  have he : Volume.reduce q (Volume.nearest x) = Volume.reduce q (Volume.rep i) :=
    (Volume.reduce_rep i).symm
  have hm (j) := (ZMod.intCast_eq_intCast_iff (Volume.nearest x j)
    (Volume.rep i j) q).mp (congrFun he j)
  choose w hw using fun j => Int.modEq_iff_add_fac.mp (hm j)
  let y := x + DCutoff.shift q w
  have hy : y.ofLp ∈ cb l.val := Volume.mem_boxAt.mp
    (show Volume.nearest y = Volume.rep i from
      funext fun j => (Volume.nearest_shift q x w j).trans (hw j).symm)
  have ha : |DCutoff.eval φ y| = |DCutoff.eval φ x| := by
    rw [show y = _ from rfl,hφ,abs_mul,abs_zpow,abs_neg,abs_one,one_zpow,one_mul]
  have ht := trace_le_direction (restrictSmooth 6 (by decide) (blocks q) φ) l (zeroIndex 2)
    (cb_sub_cube hy)
  rw [trace_restrictSmooth φ l _ (cb_sub_cube hy),show (zeroIndex 2).val = 0 from rfl,
    pa_zero] at ht
  rw [← ha]
  exact ht.trans ((hb _).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)))

end
end ConformalQFT.Lattice.Mesh.End
