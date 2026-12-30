import ConformalPhi4.WardMobilePath
import ConformalPhi4.WardMobileStart

/-! The source in the frame centered at the insertion. The common
budget only uses the size of the test box, not its location. -/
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
variable {F} (G : Context F U)
  (hf : TestAt x R M f) (hr : R+2 ≤ (r:ℝ)) (hT : 0 ≤ T)
  (ht : mass (f ∘ euclid) ≤ T) (hR : RegionSmall P B ε)

def mobileBudget (D : DCutoff) (U : PairPlan P) (M T : ℝ) (r : ℕ) :=
  max (mobilePrice P (sourceBound U.src T) T)
    (max ((P.L:ℝ)^mobileDepth r) (mobilePrefix D U M T r))

open Abstract (prepend)
include G hf hr hT ht hR in
theorem Context.mobile_sequence (hk : mobileBudget D U M T r ≤ K) (n : ℕ) :
    let l := mobileDepth r
    let d := mobilePrefix D U M T r
    Abstract.Budget K σ ρ₀ ∧
    ∃ V : MobilePath A g m C B (n+l) (mobileAnchor P.L x l) (mobileRegion P.L x r l)
        (atSource A f l) (sourceBound U.src T),
      V.c 0 = 0 ∧ (V.w 0).val.val = mobileRun A g m n r x f l ∧
      Abstract.Source K σ ρ₀ (prepend l 0 V.c) (prepend l d V.total) (prepend l d V.part) ∧
      |prepend l 0 V.c 0| + prepend l d V.total 0 ≤ K := by
  intro l d
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hk
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₂
  have hp := budget A ((one_le_pow₀ P.L1.le).trans h₃)
  have hl : 0 < l := Nat.succ_pos _
  obtain ⟨u,hu,ha,hb⟩ := mobile_start F.critical F.units G.ready hf hr ht n
  have hx := mobile_region P x r l
  have hj : Located (mobileRegion P.L x r l) (atSource A f l) :=
    located_iterate ((hf.encloses hr).located hf.bounded.compact) P.odd _ _
  have hq : mass (atSource A f l) ≤ T*σ^l := by
    rw [atSource,sourceAt_mass P.odd.pos,mul_comm]
    exact mul_le_mul_of_nonneg_right ht (pow_nonneg (shell_bounds A).1.le _)
  obtain ⟨V,hc,hw⟩ := G.mobile_path hx.1 hx.2.1 (mobile_small P x r) hj hT hq (n+l) u ha
  have he : V.total 0 ≤ d := by rw [MobilePath.total,hw]; exact hb
  have hm := V.recursion (F := F) hx.1 hx.2.1 hT hq hR h₁
  refine ⟨hp,V,hc,by rw [hw]; exact hu,(hm.prefix hp (prefix_room A h₃) hc he).source hp,?_⟩
  rw [Abstract.prepend_before _ _ hl,Abstract.prepend_before _ _ hl,abs_zero,zero_add]
  exact h₄

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
