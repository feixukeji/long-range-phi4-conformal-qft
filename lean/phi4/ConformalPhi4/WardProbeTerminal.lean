import ConformalPhi4.WardTranslateGlobal
import ConformalPhi4.WardMobileIdentity

/-! Direct terminal control at fixed depth in the zero-field norm.
Neither the source nor the second insertion loses the mixed weight. -/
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

lemma transfer_star {u : Data A} {Z : Finset Blk} {q : ℝ≥0∞}
    (hZ : AtMark A 1 Z u) (hb : Volume.star A 1 0 u ≤ q) :
    Volume.star A 0 0 (toFineLayer P.L u) ≤ q := by
  unfold Volume.star
  rw [rename_apply,relabelRemainder_globalZeroNorm P.odd.pos _ _
    (fun X _ => (hZ.2.2 X).fixed.smooth 0)]
  exact hb

include G in
lemma Context.at_terminal {u : Data A} (hu : AtMark A 0 Y u) (hx : y ∈ Y)
    (hr : RealData u) (hY : y.lev = 0) (ha : 0 ≤ a)
    (hz : Volume.star A 0 0 u ≤ ENNReal.ofReal a) (k : ℕ) :
    |(terminal A g m k u).re| ≤ a := by
  obtain ⟨v,he,hb⟩ := terminal_lift hu hx hr ha hz
  have hh := (Complex.abs_re_le_norm _).trans
    ((terminal_absolute (G.links.input.bound k) hY v.val).2.trans
      ((star_le F.small v.val).trans hb))
  simp only [terminal,terminalSum,he] at hh ⊢
  exact hh

include G hw hp ht in
lemma Context.star_step (k : ℕ) :
    Volume.star A 0 0 (shellImage A g m k j (values w)) ≤
      ENNReal.ofReal (stepPrice U T) * U.charge A w := by
  obtain ⟨h,_,hz⟩ := weighted_step F.critical G.ready hp ht k hw
  refine transfer_star h (le_trans ?_ hz)
  unfold Volume.star globalZeroNorm
  exact polymerNorm_weight_mono (by norm_num : (0:ℝ) ≤ 11) _

include G hw hp ht hv in
lemma Context.read_step (k : ℕ) (hb : U.charge A w ≤ ENNReal.ofReal a) (ha : 0 ≤ a) :
    |finalValue A g m k 1 j (values w)| ≤ stepPrice U T * a := by
  obtain ⟨y,hy⟩ := hw.1.1.1
  have h₁ := relabel_support (weighted_step F.critical G.ready hp ht k hw).1
  have h₂ : RealData (shellImage A g m k j (values w)) :=
    (oneMark_real F.critical hv k j).relabel
  have h₃ := (G.star_step hw hp ht k).trans (mul_le_mul_of_nonneg_left hb zero_le)
  rw [← ENNReal.ofReal_mul (step_pos U T).le] at h₃
  exact G.at_terminal h₁ (next_mem _ hy) h₂ rfl (mul_nonneg (step_pos U T).le ha) h₃ _

include G hw hp ht hv in
lemma Context.star_merge (k : ℕ) {v : A.RealV}
    (hg : d = 0 ∨ BlockGap (cover P.L X) (cover P.L {Δ₀}) d)
    (ha : 0 ≤ a) (hb : U.charge A w ≤ ENNReal.ofReal a) :
    |(terminal A g m (k+1) (toFineLayer P.L (merge A g m k j (values w) v.val.val))).re| ≤
      (2:ℝ)^(-d/2) * (U.rate T * a * (U.src.K₂*2*A.combined v.val)) := by
  have h₀ := source_input (show Δ₀.lev = 0 from rfl) v.val
  obtain ⟨hm,_,hz⟩ := G.ready.pinned_any F.critical (Or.inr rfl) hw h₀ hp.1 ht k
  have hz' := PairPlan.charge_le U F.small (A.representative v.val)
  have he : values (A.representative v.val) = v.val.val := rep_eq _
  rw [he] at hm hz hz'
  have ho : AtMark A 1 (cover P.L {Δ₀}) (merge A g m k j (values w) v.val.val) :=
    ⟨hm.1,fun Z hZ => hm.2.1 Z (fun h => hZ (subset_union_right.trans h)),hm.2.2⟩
  have hv' := combined_nn v.val
  have hT := U.rate_pos T
  have hU := U.src.kp
  refine G.at_terminal (relabel_support ho) (next_mem _ (mem_singleton_self Δ₀))
    (merge_real F.critical hv v.property k j).relabel rfl (by positivity) (transfer_star ho ?_) _
  have hgap := PairPlan.distance (hw.1.1.1.image _) (h₀.1.1.1.image _) hm hg
    (by norm_num : (0:ℝ) ≤ 10) (fun X => zeroFieldNorm A.S.rg.t
      (merge A g m k j (values w) v.val.val X))
    (fun X hx => by simp [hx,zeroFieldNorm])
  rw [← combined_eq] at hz'
  rw [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2^(-d/2:ℝ)),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul hT.le,ENNReal.ofReal_mul (by positivity : 0 ≤ U.src.K₂*2)]
  exact hgap.trans (mul_le_mul_of_nonneg_left (hz.trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hb zero_le) hz' zero_le zero_le)) zero_le)

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
