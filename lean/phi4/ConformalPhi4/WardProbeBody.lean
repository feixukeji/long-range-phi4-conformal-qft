import ConformalPhi4.WardProbeSeparated
import ConformalPhi4.WardProbeShift
import ConformalPhi4.WardMobileRuns

/-! One-shell response with distance gain. The two prices on the
right are the zero-field and epsilon-squared large-field charges. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 4200000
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
variable (hf : TestAt x R M f) (hr : R+2 ≤ (r:ℝ))
  (hm : mass (f ∘ euclid) ≤ T) {v : A.RealV}
  (h₀ : Volume.star A 0 1 v.val.val ≤ ENNReal.ofReal a)
  (h₁ : ENNReal.ofReal (ε^2) * Volume.large A 0 1 P.κ v.val.val ≤ ENNReal.ofReal a)

def seedCap (D : DCutoff) (U : PairPlan P) (M : ℝ) (r : ℕ) :=
  translatedPrice D U M r * fillPrice P (blocks r)

def pointCap (D : DCutoff) (U : PairPlan P) (C M T : ℝ) (r : ℕ) :=
  let z := seedCap D U M r
  4 * (stepPrice U T * z) * (2*C) + U.rate T * z * (U.src.K₂*2) + stepPrice U T * z

lemma seedCap_pos (D : DCutoff) (U : PairPlan P) (hM : 0 ≤ M) (r : ℕ) :
    0 < seedCap D U M r := mul_pos (translated_pos U D hM _) (fill_pos P _)

lemma pointCap_pos (D : DCutoff) (U : PairPlan P) (hC : 0 < C) (hM : 0 ≤ M) (T : ℝ) (r : ℕ) :
    0 < pointCap D U C M T r := by
  have h := seedCap_pos D U hM r
  have h₀ := step_pos U T
  have h₁ := U.rate_pos T
  have h₂ := U.src.kp
  unfold pointCap; positivity

include h₀ h₁ ha in
lemma combined_of_spare : A.combined v.val ≤ a := by
  apply (ENNReal.ofReal_le_ofReal_iff ha).mp
  rw [combined_eq]
  apply max_le
  · exact le_trans (polymerNorm_weight_mono (L := P.L) (i := 0) zero_le_one
      (fun X => zeroFieldNorm A.S.rg.t (v.val.val X))) h₀
  exact le_trans (mul_le_mul_of_nonneg_left (polymerNorm_weight_mono (L := P.L) (i := 0) zero_le_one
    (fun X => fieldNorm A.S.rg.h P.κ (v.val.val X))) zero_le) h₁

include G hf hr in
lemma Context.seed_cap (n : ℕ) :
    ∃ w : Family A, values w = mobileSeed A g m n r x f ∧
      Volume.Input A (2*P.κ) (boxAt x r) w ∧ RealData (values w) ∧
      U.charge A w ≤ ENNReal.ofReal (seedCap D U M r) := by
  have hε := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have h₀ := F.small.2.trans (pow_le_one₀ A.S.small.range.1.le hε)
  obtain ⟨hz,_,_,w,he,hw⟩ := mobile_seed F.critical F.small.1.1 F.units h₀ hf hr n
  obtain ⟨h,_,hb,hs⟩ := Initial.unit_bound F.critical F.small.1.1 F.units n
    (boxAt_poly P.odd.pos x r)
  refine ⟨w,he,hw,by rw [he]; exact hz,?_⟩
  have h₁ := translated_charge hf hr h (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs) U n he
  rw [seedCap,ENNReal.ofReal_mul (translated_pos U D hf.2.1 _).le]
  exact h₁.trans (mul_le_mul_of_nonneg_left ((PairPlan.mixed_le F.small _).trans
    (hb.trans (ENNReal.ofReal_le_ofReal (fill_box P x r)))) zero_le)

open MobileSource
include G ha hf hr hm h₀ h₁ in
theorem Context.probe_body (n : ℕ) :
    let d := clearance P.L (2*(blocks r).card) x 1
    let j := f ∘ euclid
    let w := mobileSeed A g m n r x f
    |mobilePair A g m n 1 j w v.val.val +
      finalValue A g m n 1 j (mobileInitial A g m n r x f v) -
      den A g m n 1 r x f * finalValue A g m n 1 0 v.val.val| ≤
        pointCap D U C M T r * (2:ℝ)^(-d/2) * a := by
  intro δ j z
  obtain ⟨w,he,hw,hv,hb⟩ := G.seed_cap hf hr n
  obtain ⟨hg,hg'⟩ := MobileSetup.distance P x r 0
  have hj := (hf.encloses hr).located hf.bounded.compact
  have hp := seedCap_pos D U hf.2.1 r
  have hgap : δ = 0 ∨ BlockGap {parentMark P.L (baseAt x)} {Δ₀} δ :=
    (mobile_distance P x r 1).imp_right fun h u hu =>
      h u (singleton_subset_iff.mpr (mobile_region P x r 1).2.1 hu)
  have h₂ := G.separate_star hw hj hm hv hp.le n v (base_mem _ _) hgap hb
  have h₃ := G.star_merge hw hj hm hv n (v := v) hg' hp.le hb
  have h₄ := G.shift_star ha hf hr hm h₀ h₁ n hg
  have h₅ := combined_of_spare ha h₀ h₁
  have hT := U.rate_pos T
  have hU := U.src.kp
  have hC := G.cp
  have h₆ := step_pos U T
  have h₇ : 0 < (2:ℝ)^(-δ/2) := by positivity
  rw [he] at h₂ h₃
  rw [mobilePair_step,den]
  refine le_trans (b := 4 * (2:ℝ)^(-δ/2) * (stepPrice U T * seedCap D U M r) * (2*C*a) +
    (2:ℝ)^(-δ/2) * (U.rate T * seedCap D U M r * (U.src.K₂*2*a)) +
    stepPrice U T * (translatedPrice D U M r * (fillPrice P (blocks r) * (2:ℝ)^(-δ/2) * a))) ?_ ?_
  · rw [show ∀ x y z w : ℝ, x+y+z-w = (x-w)+y+z by intros; ring]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) h₄)
    · exact h₂.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₅ (by positivity))
        (by positivity))
    exact h₃.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h₅ (by positivity)) (by positivity)) h₇.le)
  unfold pointCap seedCap; exact le_of_eq (by ring)

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
