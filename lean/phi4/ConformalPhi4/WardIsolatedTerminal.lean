import ConformalPhi4.WardIsolatedRegion
import ConformalPhi4.WardCleanPlan
import ConformalPhi4.WardProbeTerminal

/-! Reading a one-region input against the terminal hole ratio.
Only the zero-field difference is charged. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
namespace Frame
open EndPoint
variable (F : Frame A g m C B) {n i : ℕ}

open Initial Volume BoxStep
open scoped SchwartzMap
variable {U : PairPlan P} {K T J R M : ℝ} {r l : ℕ} {f : Test} {x : R3}
  {odd : Bool} {b : ℕ → ℝ}
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)
variable {F} (G : Context F U) {j : E3 → ℝ} {X Y : Finset Blk}
  {w : Family A} {a d : ℝ}
  (hw : Volume.Input A (2*P.κ) X w) (hp : Located X j) (ht : mass j ≤ T)
  (hv : RealData (values w)) (ha : 0 ≤ a)
open Joint

lemma terminal_error (hh : EndBound (hole A g m k)) (hy₀ : y.lev = 0)
    {w : Data A} (hw : SupportedOnPolymers P.L 0 w) (hy : Joint.At y w) (ha : 0 ≤ a)
    (hb : Volume.star A 0 0 w ≤ ENNReal.ofReal a) :
    Summable (fun X => w X 0 * hole A g m k X) ∧ ‖terminal A g m k w‖ ≤ a := by
  let v : Data A := fun X _ => w X 0
  have hf : Volume.large A 0 0 P.κ v ≤ ENNReal.ofReal a := by
    refine le_trans ?_ hb
    unfold Volume.large Volume.star globalFieldNorm globalZeroNorm
    apply polymerNorm_mono_poly
    intro X _
    refine iSup_le fun φ => ?_
    have hreg : 1 ≤ largeReg P.κ φ := Real.one_le_exp (mul_nonneg P.κp.le
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> simp))
    have he := ENNReal.ofReal_le_ofReal hreg
    rw [ENNReal.ofReal_one] at he
    exact (ENNReal.div_le_of_le_mul (by
      exact ((fieldJet_const_le φ A.S.rg.h (w X 0)).trans (value_le_zero _ _)).trans
        (le_mul_of_one_le_right zero_le he)))
  have ht : Volume.star A 0 0 v ≤ ENNReal.ofReal a := by
    refine le_trans ?_ hb
    unfold Volume.star globalZeroNorm
    apply polymerNorm_mono_poly
    exact fun X _ => (fieldJet_const_le 0 A.S.rg.t (w X 0)).trans (value_le_zero _ _)
  let u : A.V y := ⟨v,fun X h _ => hw X h 0,fun X h _ => hy X h 0,
    fun X => Regular.const _,ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf,
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht⟩
  have h := terminal_absolute hh hy₀ u
  have hq : Anchored.starNorm u ≤ a :=
    (ENNReal.ofReal_le_ofReal_iff ha).mp ((Anchored.star_eq u).trans_le ht)
  exact ⟨h.1,h.2.trans hq⟩

lemma isolated_terminal {Z : Finset Blk} (hZ : IsPoly P.L 1 Z)
    {u : Data A} (hu : ∀ X, IsPoly P.L 1 X → X ≠ Z → u X = fun _ => 0) (k : ℕ) :
    terminal A g m k (toFineLayer P.L u) =
      u Z 0 * hole A g m k (Z.image (blockAtLayer 0)) := by
  have hx : IsPoly P.L 0 (Z.image (blockAtLayer 0)) := isPoly_blockAtLayer P.odd.pos hZ
  rw [terminal,terminalSum,tsum_eq_single (Z.image (blockAtLayer 0))]
  · rw [rename_apply,relabelRemainder,dif_pos hx,map_zero]
    have he := image_blockAtLayer_image hZ.2 0
    rw [he]
  intro Y hn
  rw [rename_apply,relabelRemainder]
  split_ifs with h
  · have he : Y.image (blockAtLayer 1) ≠ Z := fun e => hn
      ((image_blockAtLayer_image h.2 1).symm.trans (congrArg (image (blockAtLayer 0)) e))
    rw [hu _ (isPoly_blockAtLayer P.odd.pos h) he,zero_mul]
  rw [zero_mul]

include G in
lemma Context.isolated_error {u z : Data A} (hX : IsPoly P.L 0 X) (hx : y ∈ X)
    (h : AtMark A 1 (cover P.L X) u)
    (hz : ∀ Y, IsPoly P.L 1 Y → Y ≠ cover P.L X → z Y = fun _ => 0)
    (hr : ∀ Y, IsPoly P.L 1 Y → ContDiff ℝ 9 (z Y))
    (ha : 0 ≤ a) (hb : Volume.star A 1 10 (u-z) ≤ ENNReal.ofReal a) (k : ℕ) :
    ‖terminal A g m k (toFineLayer P.L u) -
      z (cover P.L X) 0 * hole A g m k (nextRegion P.L X)‖ ≤ a := by
  have hZ := cover_poly P.odd hX
  have hf (Y) (hY : IsPoly P.L 1 Y) : ContDiff ℝ 9 ((u-z) Y) :=
    ((h.2.2 Y).fixed.smooth 0).sub (hr Y hY)
  have h₁ : Volume.star A 0 0 (toFineLayer P.L (u-z)) ≤ ENNReal.ofReal a := by
    rw [Volume.star,rename_apply,relabelRemainder_globalZeroNorm P.odd.pos _ _ hf]
    exact (polymerNorm_weight_mono (by norm_num : (0:ℝ) ≤ 10) _).trans hb
  have h₂ : Joint.At (parentMark P.L y) (toFineLayer P.L (u-z)) := by
    intro Y hY φ
    rw [rename_apply,relabelRemainder]
    split_ifs with hi
    · have hn : ¬cover P.L X ⊆ Y.image (blockAtLayer 1) := by
        intro hi'
        have hb' := image_subset_image (f := blockAtLayer 0) hi'
        rw [image_blockAtLayer_image hi.2] at hb'
        exact hY (hb' (next_mem _ hx))
      rw [Pi.sub_apply,Pi.sub_apply,h.2.1 _ hn,hz _ (isPoly_blockAtLayer P.odd.pos hi)
        (fun e => hn (e.symm ▸ subset_rfl)),sub_zero]
    rfl
  obtain ⟨hs,hb'⟩ := terminal_error (G.links.input.bound k) rfl (relabelRemainder_supported _) h₂ ha h₁
  have h₃ : Summable (fun Y => toFineLayer P.L z Y 0 * hole A g m k Y) := by
    refine summable_of_ne_finset_zero (s := {nextRegion P.L X}) fun Y hn => ?_
    rw [rename_apply,relabelRemainder]
    split_ifs with hi
    · have he : Y.image (blockAtLayer 1) ≠ cover P.L X := fun e => hn (mem_singleton.mpr
        ((image_blockAtLayer_image hi.2 1).symm.trans (congrArg (image (blockAtLayer 0)) e)))
      rw [hz _ (isPoly_blockAtLayer P.odd.pos hi) he,zero_mul]
    rw [zero_mul]
  have heq : terminal A g m k (toFineLayer P.L u) =
      terminal A g m k (toFineLayer P.L (u-z)) + terminal A g m k (toFineLayer P.L z) := by
    unfold terminal terminalSum
    change Summable (fun Y => toFineLayer P.L (u-z) Y 0 * hole A g m k Y) at hs
    rw [← hs.tsum_add h₃]
    refine tsum_congr fun Y => ?_
    simp only [map_sub,Pi.sub_apply,sub_mul,sub_add_cancel]
  rw [heq,isolated_terminal hZ hz,nextRegion,add_sub_cancel_right]
  exact hb'

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
