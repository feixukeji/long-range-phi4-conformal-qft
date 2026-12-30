import ConformalPhi4.WardCentralTrack
import ConformalPhi4.WardMobileSource
import ConformalPhi4.WardMobileJoined

/-! Common budget and reach for translated sources. -/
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
variable {F} {q : Track F n odd} (hq : q.Fits b)
  (V : MobileSource A g m C B U M T K n r x f)

def mobileTotal (D : DCutoff) (U : PairPlan P) (C M T : ℝ) (r : ℕ) :=
  let W := reachPrice (2*(blocks r).card)
  max (mobileBudget D U M T r) (max (runPrice P (sourceBound U.src T) T) (max (P.L:ℝ)
    (max (mobileShiftPrice D U M T r)
      (max (collisionPrice U T 1 * W) (max (mobileFee U C T * W) (4 * W))))))

structure MobileSetup (F : Frame A g m C B) (U : PairPlan P) (R M T K : ℝ) (r : ℕ)
    (x : R3) (f : Test) : Prop where
  ctx : Context F U
  laws : MobileLaws A g m
  small : RegionSmall P B ε
  test : TestAt x R M f
  radius : R+2 ≤ (r:ℝ)
  total : 0 ≤ T
  mass_le : mass (f ∘ euclid) ≤ T
  path : mobileBudget D U M T r ≤ K
  price : runPrice P (sourceBound U.src T) T ≤ K
  large : (P.L:ℝ) ≤ K
  shift : mobileShiftPrice D U M T r ≤ K
  early : collisionPrice U T 1 * reachPrice (2*(blocks r).card) ≤ K
  late : mobileFee U C T * reachPrice (2*(blocks r).card) ≤ K
  last : 4 * reachPrice (2*(blocks r).card) ≤ K

lemma Context.mobile_setup (G : Context F U) (H : MobileLaws A g m) (h : RegionSmall P B ε)
    (hf : TestAt x R M f) (hr : R+2 ≤ (r:ℝ)) (hT : 0 ≤ T) (ht : mass (f ∘ euclid) ≤ T)
    (hk : mobileTotal D U C M T r ≤ K) : MobileSetup F U R M T K r x f := by
  unfold mobileTotal at hk
  simp only [max_le_iff] at hk
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hk
  exact ⟨G,H,h,hf,hr,hT,ht,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩

namespace MobileSetup
variable (S : MobileSetup F U R M T K r x f)
include S

lemma budget : Abstract.Budget K σ ρ₀ := Frame.budget A (P.L1.le.trans S.large)

lemma located (i : ℕ) : Located (mobileRegion P.L x r i) (atSource A f i) :=
  located_iterate ((S.test.encloses S.radius).located S.test.bounded.compact) P.odd _ _

lemma source_mass (i : ℕ) : mass (atSource A f i) ≤ T*σ^i := by
  rw [atSource,sourceAt_mass P.odd.pos,mul_comm]
  exact mul_le_mul_of_nonneg_right S.mass_le (pow_nonneg (shell_bounds A).1.le _)

lemma bound (i : ℕ) : mass (atSource A f i) ≤ T := Initial.mass_le S.mass_le A i

lemma trajectory (n : ℕ) : Nonempty (MobileSource A g m C B U M T K n r x f) :=
  S.ctx.mobile_source S.test S.radius S.mass_le S.total S.small S.path n

omit S in
lemma distance (P : Plan N) (x : R3) (r i : ℕ) :
    let δ := clearance P.L (2*(blocks r).card) x (i+1)
    let X := mobileRegion P.L x r i
    (δ = 0 ∨ BlockGap X {Δ₀} δ) ∧
    (δ = 0 ∨ BlockGap (cover P.L X) (cover P.L {Δ₀}) δ) := by
  intro δ X
  have hg := mobile_distance P x r i
  refine ⟨?_,mobile_cover_gap (boxAt_poly P.odd.pos x r) (base_mem _ _) (boxAt_card _ _)
    (base_cube x) i⟩
  have hv : δ ≤ clearance P.L (2*(blocks r).card) x i := by
    unfold δ clearance
    have h₁ := div_le_div_of_nonneg_left (norm_nonneg x)
      (pow_pos (zero_lt_one.trans P.L1) i) (pow_le_pow_right₀ P.L1.le (Nat.le_succ i))
    change ‖x‖ / (P.L:ℝ)^(i+1) ≤ ‖x‖ / (P.L:ℝ)^i at h₁
    exact max_le_max le_rfl (by linarith only [h₁])
  rcases hg with h|h
  · exact Or.inl (le_antisymm (hv.trans_eq h) (le_max_left _ _))
  right
  intro a ha b hb
  obtain ⟨q,hq⟩ := h a ha b hb
  exact ⟨q,(add_le_add hv le_rfl).trans hq⟩

end MobileSetup
end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
