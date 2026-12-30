import ConformalPhi4.WardMobileRead

/-! Reading after the step on the four local corrections. -/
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
variable {F} (G : Context F U) {j : E3 → ℝ} {X Y : Finset Blk} (hy : y.lev = 0)
  (hX : IsPoly P.L 0 X) (hx : y ∈ X) (hj : Located X j) {a : ℝ}
variable (ht : mass j ≤ T) (hT : 0 ≤ T)
  (W : MobileStep A g m C B k y X j (sourceBound U.src T))
  (w : RealAt A y) (hw : AtMark A 0 X w.val.val)
  (v : A.RealV) (hv : Spare v.val a)

include G hy ht hT hX hv in
theorem MobileStep.expand (hj : Ward1.BC j) (c α : ℝ) (l : ℕ) :
    let z := unitMark A g m k X
    let t := contact A g m k X v.val.val
    let p := nextSource P.L (scalingDimension ε) j
    let R := finalValue A g m (k+1) l p
    let V := shellImage A g m k 0 v.val.val
    let M := fun q u => R (toFineLayer P.L (merge A g m k q u v.val.val))
    R (mobileData A g m k j X c α w.val (W.update c w.val).val v.val.val) =
      M j w.val.val + c * (M j z - M 0 z) +
      c * (R (shellImage A g m k j t) - R (shellImage A g m k 0 t)) +
      -R (collectedSum A g m k w.val V) +
      -(α * R (contact A g m (k+1) {Δ₀} (W.update c w.val).val)) := by
  have h₀ := (located_zero X).1
  have ht₀ : mass 0 ≤ T := by simpa [mass] using hT
  have hz := G.center_merge hy ht W.u v hj k
  have hz' := G.center_merge hy ht₀ W.u v h₀ k
  rw [W.exact_unit] at hz hz'
  have h₁ := G.center_contact_data hX v hv k
  have h₂ := G.center_sum hy w (F.freeR k v) (F.free_spare G.cp G.step k v) k
  rw [F.free_formula] at h₂
  obtain ⟨hq,_⟩ := W.output_spare G hy hT zero_le_one le_rfl
    (show mass j ≤ T*1 by rwa [mul_one]) c w
  obtain ⟨t,he,_⟩ := collect_spare F.critical (y := parentMark P.L y) rfl
    (Wick.single_poly P.L (show Δ₀.lev = 0 from rfl)) F.small F.units (Or.inl rfl)
    (W.output F c w) hq hq.even (mem_union_left _ (mem_singleton_self Δ₀)) (k+1)
  exact G.evaluate_seven (nextSource_BC (zero_lt_one.trans P.L1) (scalingDimension ε) hj)
    (next_bound A ht) (k+1) l c α (G.center_merge hy ht w v hj k) hz hz'
    (G.center_shell ht hj k h₁) (G.center_shell ht₀ h₀ k h₁) h₂ ⟨t,he⟩

lemma mobile_account {c d α w z u f h S s P' b Z m m₁ m₀ t t₀ r₁ r₂ : ℝ}
    (h₁ : w + c*z = u + h + c*f)
    (h₂ : f + (m₀+t₀) = S) (h₃ : h + r₁ = d*S)
    (h₄ : S = s + α*Z) (h₅ : u + α*r₂ = P' + α*b) :
    c*(z + m₁ + t) + (w+m) - ((c+d)*s + P' + α*((c+d)*Z + b)) =
      m + c*(m₁-m₀) + c*(t-t₀) + -r₁ + -(α*r₂) := by
  linear_combination h₁ + c*h₂ + h₃ + (c+d)*h₄ + h₅

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
