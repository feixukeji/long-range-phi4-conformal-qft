import ConformalPhi4.WardBulkMixedRead

/-! The sharp response bound at depth one for a general mark in the
norm used by the coordinate charts. -/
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
open MobileSource
section Body
variable (hf : TestAt x R M f) (hr : R+2 ≤ (r:ℝ)) (hm : mass (f ∘ euclid) ≤ T)

include G hf hr hm in
theorem Context.mixed_body (n : ℕ) (v : A.RealV) :
    let d := clearance P.L (2*(blocks r).card) x 1
    let j := f ∘ euclid
    let w := mobileSeed A g m n r x f
    |mobilePair A g m n 1 j w v.val.val +
      finalValue A g m n 1 j (mobileInitial A g m n r x f v) -
      den A g m n 1 r x f * finalValue A g m n 1 0 v.val.val| ≤
        pointCap D U C M T r * (2:ℝ)^(-d/2) * A.combined v.val := by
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
  have h₄ := G.contact_mixed hf hr hm n v hg'
  rw [he] at h₂ h₃
  rw [mobilePair_step,den,show ∀ x y z w : ℝ, x+y+z-w = (x-w)+y+z by intros; ring]
  refine (abs_add_le _ _).trans (((add_le_add ((abs_add_le _ _).trans (add_le_add h₂ h₃)) h₄)).trans_eq ?_)
  unfold pointCap seedCap
  ring


end Body
variable (hD : MobileFloor A g m) (hf : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ))
  (hT : mass (f ∘ euclid) ≤ T)

include G hD hf hr hT in
theorem Context.mixed_one (n : ℕ) (v : A.RealV)
    (x : R3) :
    |reading A g m n 1 r (-x) (recenter f hf.compact x) v| ≤
      responsePrice D U C R M T r * A.combined v.val * Abstract.reach P.L ‖x‖ 0 := by
  let a := A.combined v.val
  have ha := combined_nn v.val
  let j := recenter f hf.compact x
  let D₀ := den A g m n 1 r (-x) j
  let z := reading A g m n 1 r (-x) j v
  have h := hD hf hr n 1 x
  have hn : D₀ ≠ 0 := by
    intro h₀
    change 1 ≤ _ * |D₀| at h
    rw [h₀,abs_zero,mul_zero] at h; linarith
  have hb := G.mixed_body (recenter_test hf x) hr
    ((recenter_mass f hf.compact x).trans_le hT) n v
  let L := 2*(blocks r).card
  have hq : 0 < floorPrice D R M := Real.exp_pos _
  have hp := pointCap_pos D U G.cp hf.2.1 T r
  have ht := reach_bound P.odd.pos L 0 (-x) 1 le_rfl
  rw [norm_neg] at ht
  have hz : |D₀*z| ≤ pointCap D U C M T r * (2:ℝ)^(-clearance P.L L (-x) 1/2) * a := by
    unfold z reading
    rw [mul_sub,mul_div_cancel₀ _ hn]
    exact hb
  calc
    _ ≤ floorPrice D R M * |D₀| * |z| := le_mul_of_one_le_left (abs_nonneg _) h
    _ = floorPrice D R M * |D₀*z| := by rw [abs_mul,mul_assoc]
    _ ≤ floorPrice D R M * (pointCap D U C M T r *
        (reachPrice L * Abstract.reach P.L ‖x‖ 0) * a) :=
      mul_le_mul_of_nonneg_left (hz.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht hp.le) ha)) hq.le
    _ = _ := by unfold responsePrice L; ring


end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
