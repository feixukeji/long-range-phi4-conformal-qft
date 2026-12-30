import ConformalPhi4.WardProbeTerminal
import ConformalPhi4.WardMobileShift

/-! The fixed-depth cost of translating and collecting a mark, in
the mixed norm with one spare power. -/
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
variable (hf : TestAt x R M f) (hr : R+2 ≤ (r:ℝ))
  (hm : mass (f ∘ euclid) ≤ T) {v : A.RealV}
  (h₀ : Volume.star A 0 1 v.val.val ≤ ENNReal.ofReal a)
  (h₁ : ENNReal.ofReal (ε^2) * Volume.large A 0 1 P.κ v.val.val ≤ ENNReal.ofReal a)

lemma translated_pos (U : PairPlan P) (D : DCutoff) (hM : 0 ≤ M) (r : ℕ) :
    0 < translatedPrice D U M r := by
  have ht := U.src.kp
  have hp := jetPrice_pos P D hM
  have hs : 0 < shiftCost D P.κ M r := Real.exp_pos _
  have h := starCost_nn P
  unfold translatedPrice
  positivity

lemma fill_box (P : Plan N) (x : R3) (r : ℕ) :
    fillPrice P (boxAt x r) ≤ fillPrice P (blocks r) :=
  Fill.price_mono (one_le_pow₀ P.L1.le) zero_le_one (boxAt_card _ _)

include h₁ in
lemma finite_spare : ∃ t : ℝ, Spare v.val t := by
  have hp := A.S.small.range.1
  refine ⟨max 0 (a/ε^2),le_max_left _ _,?_⟩
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  rw [ENNReal.ofReal_div_of_pos (by positivity : 0 < ε^2),
    ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne')
      (Or.inl ENNReal.ofReal_ne_top),mul_comm]
  exact h₁

include G ha hf hr hm h₀ h₁ in
theorem Context.shift_star (n : ℕ) (hg : d = 0 ∨ BlockGap (boxAt x r) {Δ₀} d) :
    |finalValue A g m n 1 (f ∘ euclid) (mobileInitial A g m n r x f v)| ≤
      stepPrice U T * (translatedPrice D U M r * (fillPrice P (blocks r) * (2:ℝ)^(-d/2) * a)) := by
  have hx := boxAt_poly P.odd.pos x r
  have hj := (hf.encloses hr).located hf.bounded.compact
  obtain ⟨t,hv⟩ := finite_spare h₁
  obtain ⟨hz,_,_,k,he,hi⟩ := initial_data (F := F) hf hr v hv n
  rw [← he] at hz
  have h := contact_support F.critical hx F.small.1.1 n v.val
  let Z := contact A g m n (boxAt x r) v.val.val
  obtain ⟨hl,hs⟩ := contact_cost F.critical hx rfl F.small.1.1 F.units n v.val
    (by norm_num : (-1:ℝ) ≤ 0) le_rfl hg
  rw [zero_add] at hl hs
  have hfin : ENNReal.ofReal (fillPrice P (boxAt x r) * (2:ℝ)^(-d/2)) * Volume.large A 0 1 P.κ v.val.val ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv.2)
  have hfin' : ENNReal.ofReal (fillPrice P (boxAt x r) * (2:ℝ)^(-d/2)) * Volume.star A 0 1 v.val.val ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h₀)
  have hp := translated_pos U D hf.2.1 r
  have hq := fill_pos P (blocks r)
  have hf₀ := fill_pos P (boxAt x r)
  have hcost := translated_charge hf hr h (ne_top_of_le_ne_top hfin hl) (ne_top_of_le_ne_top hfin' hs)
    U n he
  have hZ : mixed A 0 P.κ Z ≤ ENNReal.ofReal (fillPrice P (blocks r) * (2:ℝ)^(-d/2) * a) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    have hh : ENNReal.ofReal (fillPrice P (boxAt x r) * (2:ℝ)^(-d/2)) ≤
        ENNReal.ofReal (fillPrice P (blocks r) * (2:ℝ)^(-d/2)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (fill_box P x r) (by positivity))
    apply max_le
    · exact hs.trans (mul_le_mul hh h₀ zero_le zero_le)
    refine (mul_le_mul_of_nonneg_left hl zero_le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul hh h₁ zero_le zero_le
  rw [← he]
  refine G.read_step hi hj hm hz n ?_ (by positivity)
  rw [ENNReal.ofReal_mul hp.le]
  exact hcost.trans (mul_le_mul_of_nonneg_left hZ zero_le)

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
