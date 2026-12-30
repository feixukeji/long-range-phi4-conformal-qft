import ConformalPhi4.WardHoleUnit

/-! The contact restriction as a linear map. Its full negative-weight
norm and its terminal evaluation both retain the distance gain. -/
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
namespace EndPoint
open Volume Polymer Cluster Ins
variable {X Y Z : Finset Blk} {x : Blk} {d : ℝ}

variable (H : A.Critical g m) {Λ : Finset Blk} {r : ℕ}
variable (hε : Small P ε) (hl : Limits A g m)
variable (B₀ : Finset Blk)

def keep (A : D.Dynamics P ε) (B₀ : Finset Blk) (v : Data A) : Data A :=
  fun X => if Apart (Tch P.L) X B₀ then fun _ => 0 else v X

lemma keep_cost (v : A.V y) (q : Option ℝ) (t : ℝ) :
    globalCost P.L 0 0 t q (keep A B₀ v.val) ≤ globalCost P.L 0 0 t q v.val := by
  refine polymerNorm_mono_poly fun X _ => ?_
  unfold keep
  split
  · cases q <;> simp [localCost,fieldNorm,zeroFieldNorm]
  exact le_rfl

lemma keep_mem (v : A.V y) : Anchored P.L A.S.rg.h A.S.rg.t P.κ y (keep A B₀ v.val) := by
  have h := Anchored.spec v
  refine ⟨fun X hx φ => ?_,fun X hx φ => ?_,fun X => ?_,
    ne_top_of_le_ne_top h.field (keep_cost B₀ v (some P.κ) _),
    ne_top_of_le_ne_top h.star (keep_cost B₀ v none _)⟩
  · unfold keep; split; rfl; exact h.support _ hx _
  · unfold keep; split; rfl; exact h.anchor _ hx _
  · unfold keep; split; exact Regular.const _; exact h.regular X

def mask (A : D.Dynamics P ε) (y : Blk) (B₀ : Finset Blk) : Module.End ℝ (A.V y) where
  toFun v := ⟨_,keep_mem B₀ v⟩
  map_add' v w := by
    apply Subtype.ext
    change keep A B₀ (v.val + w.val) = keep A B₀ v.val + keep A B₀ w.val
    funext X φ
    simp only [keep,Pi.add_apply]; split <;> simp
  map_smul' c v := by
    apply Subtype.ext
    change keep A B₀ (c • v.val) = c • keep A B₀ v.val
    funext X φ
    simp only [keep,Pi.smul_apply]; split <;> simp

lemma mask_val (v : A.V y) (X) (φ) :
    (mask A y B₀ v).val X φ = if Apart (Tch P.L) X B₀ then 0 else v.val X φ := by
  change keep A B₀ v.val X φ = _
  unfold keep; split <;> rfl

lemma mask_real {v : A.V y} (hv : RealData v.val) : RealData (mask A y B₀ v).val := by
  intro X φ
  rw [mask_val]
  split; exact map_zero _; exact hv _ _

lemma mask_cost (hB : Level B₀) (hd : BlockGap B₀ {y} d)
    (v : A.V y) (q : Option ℝ) (t : ℝ) :
    globalCost P.L 0 (-1) t q (mask A y B₀ v).val ≤
      ENNReal.ofReal ((2:ℝ)^(-d/2)) * globalCost P.L 0 0 t q v.val := by
  have hu (X) : localCost t q ((mask A y B₀ v).val X) =
      if Apart (Tch P.L) X B₀ then 0 else localCost t q (v.val X) := by
    change localCost t q (keep A B₀ v.val X) = _
    unfold keep
    split
    · cases q <;> simp [localCost,fieldNorm,zeroFieldNorm]
    rfl
  unfold globalCost
  simp_rw [hu]
  have h := contact_distance P.odd.pos hB (singleton_nonempty y) hd 0
    (fun X => localCost t q (v.val X))
  rw [zero_sub] at h
  apply h
  intro X _ hn
  apply singleton_subset_iff.mpr
  by_contra hx
  have he : v.val X = fun _ => 0 := funext ((Anchored.spec v).anchor X hx)
  apply hn
  cases q <;> simp [he,localCost,fieldNorm,zeroFieldNorm]

lemma terminal_absolute {w : Finset Blk → ℂ} (hw : EndBound w) (hy : y.lev = 0) (v : A.V y) :
    Summable (fun X => v.val X 0 * w X) ∧
      ‖terminalSum (A := A) w v.val‖ ≤ Anchored.starNorm v := by
  have hs := weight_sum hy v zero_le_two ((by norm_num : (2:ℝ) ≤ 8).trans (eight P))
  have h (X) : ‖v.val X 0 * w X‖ ≤ weightAt 2 v X := by
    by_cases hx : v.val X 0 = 0
    · simp [weightAt,hx]
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hw X (anchored_zero v hx).1.2) (norm_nonneg _)
  have hi := Summable.of_norm_bounded hs.1 h
  exact ⟨hi,(norm_tsum_le_tsum_norm hi.norm).trans ((hi.norm.tsum_le_tsum h hs.1).trans hs.2)⟩

lemma mask_value {w : Finset Blk → ℂ} (hw : EndBound w) (hB : Level B₀)
    (hy : y.lev = 0) (hd : d = 0 ∨ BlockGap B₀ {y} d) (v : A.V y) :
    ‖terminalSum (A := A) w (mask A y B₀ v).val‖ ≤ (2:ℝ)^(-d/2) * Anchored.starNorm v := by
  have hs := weight_sum hy v (by norm_num : (0:ℝ) ≤ 4) ((by norm_num : (4:ℝ) ≤ 8).trans (eight P))
  have h (X) : ‖(mask A y B₀ v).val X 0 * w X‖ ≤ (2:ℝ)^(-d/2) * weightAt 4 v X := by
    have hn := weight_nn (by norm_num : (0:ℝ) ≤ 4) v X
    rw [mask_val]
    split
    · rw [zero_mul,norm_zero]; positivity
    rename_i ha
    by_cases hx : v.val X 0 = 0
    · rw [hx,zero_mul,norm_zero]; positivity
    obtain ⟨hp,hx'⟩ := anchored_zero v hx
    have hl : d/2 ≤ X.card := by
      rcases hd with rfl|hd
      · simp
      exact gap_of_contact P.odd.pos hB (singleton_nonempty _) hd hp (singleton_subset_iff.mpr hx') ha
    rw [norm_mul,mul_comm,weightAt,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((hw X hp.2).trans ?_) (norm_nonneg _)
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,← Real.rpow_natCast,← Real.rpow_natCast (2:ℝ) (2*X.card),
      ← Real.rpow_add (by norm_num : (0:ℝ) < 2),Nat.cast_mul,Nat.cast_ofNat]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have hb := hs.1.mul_left ((2:ℝ)^(-d/2))
  have hi := Summable.of_norm_bounded hb h
  refine (norm_tsum_le_tsum_norm hi.norm).trans ((hi.norm.tsum_le_tsum h hb).trans ?_)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hs.2 (by positivity)

end EndPoint
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
