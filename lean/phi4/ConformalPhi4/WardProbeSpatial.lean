import ConformalPhi4.WardProbeBody
import ConformalPhi4.WardFrameChart

/-! The fixed-depth response estimate with a constant independent
of the layer. The extra power costs exactly two on a Wick column. -/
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

lemma single_star {v : A.V y} (hy : y.lev = 0)
    (h : ∀ X, X ≠ {y} → v.val X = fun _ => 0) :
    Volume.star A 0 1 v.val ≤ ENNReal.ofReal (2*Anchored.starNorm v) := by
  let q := fun X => zeroFieldNorm A.S.rg.t (v.val X)
  have h₁ := Fill.rooted (L := P.L) (x := y) 0 q {{y}} (by
    intro X hx; rw [mem_singleton] at hx; subst X
    exact ⟨Wick.single_poly _ hy,mem_singleton_self _⟩)
  rw [sum_singleton] at h₁
  have h₂ := Wick.single_cost (L := P.L) (i := 0) (p := 1) (h := A.S.rg.t) (k := none)
    (F := v.val) (y := y) (fun X _ => h X)
  have he : polymerWeight P.L 1 {y} = 2 * polymerWeight P.L 0 {y} := by
    simp [polymerWeight,ENNReal.ofReal_mul]
  rw [he,mul_assoc] at h₂
  rw [ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_ofNat,Anchored.star_eq]
  exact h₂.trans (mul_le_mul_of_nonneg_left h₁ zero_le)

def responsePrice (D : DCutoff) (U : PairPlan P) (C R M T : ℝ) (r : ℕ) :=
  floorPrice D R M * pointCap D U C M T r * reachPrice (2*(blocks r).card)

lemma responsePrice_pos (D : DCutoff) (U : PairPlan P) (hC : 0 < C) (R : ℝ)
    (hM : 0 ≤ M) (T : ℝ) (r : ℕ) : 0 < responsePrice D U C R M T r :=
  mul_pos (mul_pos (Real.exp_pos _) (pointCap_pos D U hC hM _ _)) (by unfold reachPrice; positivity)

variable (hD : MobileFloor A g m) (hf : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ))
  (hT : mass (f ∘ euclid) ≤ T)

include G hD hf hr hT ha in
theorem Context.depth_one (n : ℕ) (v : A.RealV)
    (h₀ : Volume.star A 0 1 v.val.val ≤ ENNReal.ofReal a)
    (h₁ : ENNReal.ofReal (ε^2) * Volume.large A 0 1 P.κ v.val.val ≤ ENNReal.ofReal a)
    (x : R3) :
    |reading A g m n 1 r (-x) (recenter f hf.compact x) v| ≤
      responsePrice D U C R M T r * a * Abstract.reach P.L ‖x‖ 0 := by
  let j := recenter f hf.compact x
  let D₀ := den A g m n 1 r (-x) j
  let z := reading A g m n 1 r (-x) j v
  have h := hD hf hr n 1 x
  have hn : D₀ ≠ 0 := by
    intro h₀
    change 1 ≤ _ * |D₀| at h
    rw [h₀,abs_zero,mul_zero] at h; linarith
  have hb := G.probe_body ha (recenter_test hf x) hr
    ((recenter_mass f hf.compact x).trans_le hT) h₀ h₁ n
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

def wickVector (F : Frame A g m C B) (j : Wick.Power) (n : ℕ) : A.RealV :=
  ⟨F.vectorAt n j,((physical_iff _).mp (F.vector_phys n j)).1⟩

def wickResponse (F : Frame A g m C B) (r : ℕ) (f : Test) (hf : HasCompactSupport f)
    (j : Wick.Power) (n : ℕ) (x : R3) :=
  reading A g m n 1 r (-x) (recenter f hf x) (F.wickVector j n)

include G hD hf hr hT in
theorem Context.wick_spatial (j : Wick.Power) (n : ℕ) (x : R3) :
    |F.wickResponse r f hf.compact j n x| ≤
      responsePrice D U C R M T r * (2*readPrice P j) * Abstract.reach P.L ‖x‖ 0 := by
  let v := F.wickVector j n
  have h : ∀ X, X ≠ {Δ₀} → v.val.val X = fun _ => 0 := by
    intro X hX
    change (F.vector n j).val.val X = _
    rw [(F.vector n j).eq,wickData,Wick.off hX]
  have hp := readPrice_pos P j
  have hc : A.combined v.val ≤ readPrice P j := F.vector_cost _ _
  refine G.depth_one (by positivity : 0 ≤ 2*readPrice P j) hD hf hr hT n v
    ((single_star rfl h).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hc) zero_le_two))) ?_ x
  refine (mul_le_mul_of_nonneg_left (spare_single rfl h).2 zero_le).trans ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal ((mul_left_comm _ _ _).trans_le
    (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hc) zero_le_two))

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
