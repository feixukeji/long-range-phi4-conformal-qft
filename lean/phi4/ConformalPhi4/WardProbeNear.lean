import ConformalPhi4.WardProbeVacuum

/-! The fixed-depth comparison on every box containing the
distinguished unit block. -/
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
variable {u v z : Data A} (hX : IsPoly P.L 0 X)
  (hf : TestAt x R M f) (hr : R+2 ≤ (r:ℝ))
  (hS : CleanRadius P U.src.CL U.src.cL U.src.er U.src.stepRatio ε)
open Wick FluctuationLaw
variable (hx : Δ₀ ∈ X) (p : Option Power)
local notation "VX" => BMS.Field A.S.rg.σ A.S.rg.hσ X
variable {b₀ : ℕ} (hB : X.card ≤ b₀) (hj : Located X (f ∘ euclid))
  (hm : mass (f ∘ euclid) ≤ T)
open MobileSource ConformalPhi4.Lattice
variable (hD : MobileFloor A g m) (h : BoundedTest R M f)

lemma recentered_mean (A : D.Dynamics P ε) (hf : HasCompactSupport f) (n : ℕ) (x : R3) :
    probeMean A (recenter f hf x) n 0 = probeMean A f n x := by
  unfold probeMean
  rw [← integral_add_right_eq_self (fun y => D.P (scalingDimension ε) (P.L:ℝ)⁻¹
    ((P.L:ℝ)^n) (x-y) * f y) x]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [recenter_apply,show x-(y+x) = 0-y by abel]

def nearPrice (D : DCutoff) (U : PairPlan P) (R M T : ℝ) (r : ℕ) :=
  quotientPrice D U T M r (blocks r).card (floorPrice D R M) + vacuumPrice D U

include G hr hS hm hD h in
theorem Context.near (j : Power) (n : ℕ) (x : R3) (hx : Δ₀ ∈ boxAt (-x) r) :
    |F.wickResponse r f h.compact j n x - (column j).gaussian (missing A) (probeMean A f n x)| ≤
      nearPrice D U R M T r * ε^(1/2:ℝ) := by
  let f' := recenter f h.compact x
  let Y := boxAt (-x) r
  have hf' := recenter_test h x
  have hj := (hf'.encloses hr).located hf'.bounded.compact
  have hm' := (recenter_mass f h.compact x).trans_le hm
  have ht := G.quotient (boxAt_poly P.odd.pos _ _) hf' hr hS hx (some j)
    (boxAt_card _ _) hj hm' n (d := floorPrice D R M) (Real.exp_pos _) (hD h hr n 1 x)
  have hv := G.vacuum hS n j
  obtain ⟨w,he,hw,_⟩ := G.seed_cap hf' hr n
  have hz := G.links.early.touch n 1 Y _ hj w hw Δ₀ hx Δ₀ rfl
    (tch_refl P.odd.pos _) (F.vectorAt n j)
  rw [he] at hz
  have h₀ : mobilePair A g m n 1 (f' ∘ euclid) (mobileSeed A g m n r (-x) f')
      (F.wickVector j n).val.val = 0 := by
    unfold mobilePair
    exact congrArg Complex.re hz
  rw [prediction,probeScalar,recentered_mean] at ht
  rw [wickResponse,reading,h₀,zero_add,← gaussian_subtract,nearPrice,add_mul]
  rw [show ∀ a b c d : ℝ, a-b-(c-d) = (a-c)-(b-d) by intros; ring]
  exact (abs_sub _ _).trans (add_le_add ht hv)

lemma box_center {s : ℝ} (hs : s+1 ≤ (r:ℝ)) {x : R3} (hx : ‖x‖ ≤ s) :
    Δ₀ ∈ boxAt (-x) r := by
  apply (boxAt_mem _ _).mpr
  intro i
  have ht := nearest_bound (-x) i
  have hq := PiLp.norm_apply_le (-x) i
  rw [norm_neg,Real.norm_eq_abs] at hq
  have hp := abs_le.mp ht
  have hh := abs_le.mp hq
  simp only [Pi.zero_apply,zero_sub,abs_neg]
  exact_mod_cast (show |(↑(nearest (-x) i) : ℝ)| ≤ (r:ℝ) from abs_le.mpr
    ⟨by linarith,by linarith⟩)

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
