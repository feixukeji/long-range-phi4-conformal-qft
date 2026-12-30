import ConformalPhi4.WardSpectralTracks
import ConformalPhi4.WardDerivativeCenter

/-! Centered contact bounds with the spectral envelope, on a common
test ball. The radius and the test norm enter the budget before either
cutoff is chosen. -/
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
open Dichotomy
variable {F} (G : Context F U) {a t : ℝ}
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "O" => A.Center (-1)
local notation "E" => A.Center 1
local notation "Z₁" => ℝ × O
local notation "Z₂" => ℝ × ℝ × E
variable (F)
variable {F}

include G in
theorem Context.center_contact (q : Track F k odd) (h : q.Fits b)
    (hf : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ)) (hT : 0 ≤ T) (ht : mass (f ∘ euclid) ≤ T)
    (hK : contactBudget D U C 1 R M T r ≤ K) (n l : ℕ) (hx : x.ofLp ∈ cube Δ₀.pos) :
    Abstract.Budget K σ ρ₀ ∧
      ∃ c B' e : ℕ → ℝ, Abstract.Source K σ ρ₀ c B' e ∧ |c 0| + B' 0 ≤ K ∧
        Nonempty (Abstract.Contact K σ ρ₀ P.L ‖x‖ odd l c B' e (fun i => b (n+i))
          (response A g m (k+n) l r f (q.v n).val)) := by
  obtain ⟨S,hd⟩ := G.setup zero_le_one hf hr hT ht hK
  obtain ⟨V,he,_,hv⟩ := q.path G h n
  have h₀ : (q.v n).val = (V.v 0).val := Subtype.ext (he 0).symm
  rw [h₀]
  exact ⟨S.budget,PointPath.actual_contact S V hx l hv (hd _ _)⟩

theorem Track.odd_image (q : Track F k true) (n : ℕ) :
    (q.v n).val.val = propagate A g m k 0 (q.v 0).val.val n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he := q.step n
    rw [q.zero n rfl,zero_smul,add_zero] at he
    rw [propagate,source_empty,← ih,← he,F.free_formula,rename_apply]

include G in
theorem Context.slope_track :
    letI := A.centerAdd (-1)
    letI := A.centerScalar (-1)
    ∃ S : ℕ → Module.End ℝ (ℝ × O × Z₁), ∃ z : ℝ × O × Z₁,
      Abstract.OddColumns S (Wick.rate P.L ε .linear) (oddLoss P B ε)
        (columnPrice P C B .linear * ε) ∧
      ∃ H : ℝ, 0 ≤ H ∧ ∃ q : Track F 0 true,
        q.Fits (fun i => H * ‖it S i z‖) ∧
        ∀ n, (q.v n).val.val = propagate A g m 0 0 (derivativeData A g m Δ₀ 0) n := by
  let := A.centerAdd (-1)
  let := A.centerScalar (-1)
  obtain ⟨S,⟨p⟩,hS⟩ := F.lagged_odd 0
  obtain ⟨z,hz,hsp,_⟩ := F.derivative_center
  obtain ⟨H,hH,h⟩ := G.odd_envelope 0 z hsp p
  let q := F.oddTrack 0 z
  have h₀ : (q.v 0).val.val = derivativeData A g m Δ₀ 0 := hz
  exact ⟨S,p.start z,hS,H,hH,q,h,fun n => by rw [q.odd_image,h₀]⟩

include G in
theorem Context.slope_contact (R M T : ℝ) (r : ℕ) (hr : R+2 ≤ (r:ℝ)) (hT : 0 ≤ T) :
    letI := A.centerAdd (-1)
    letI := A.centerScalar (-1)
    ∃ S : ℕ → Module.End ℝ (ℝ × O × Z₁), ∃ z : ℝ × O × Z₁,
      Abstract.OddColumns S (Wick.rate P.L ε .linear) (oddLoss P B ε)
        (columnPrice P C B .linear * ε) ∧
      ∃ H : ℝ, 0 ≤ H ∧ ∀ K ≥ contactBudget D U C 1 R M T r,
        ∀ f : Test, BoundedTest R M f → mass (f ∘ euclid) ≤ T → ∀ n l (x : R3),
          x.ofLp ∈ cube Δ₀.pos → Abstract.Budget K σ ρ₀ ∧
          ∃ c B' e : ℕ → ℝ, Abstract.Source K σ ρ₀ c B' e ∧ |c 0| + B' 0 ≤ K ∧
            Nonempty (Abstract.Contact K σ ρ₀ P.L ‖x‖ true l c B' e
              (fun i => H * ‖it S (n+i) z‖)
              (insertionValue A g m n l r f (derivativeData A g m Δ₀ 0))) := by
  let := A.centerAdd (-1)
  let := A.centerScalar (-1)
  obtain ⟨S,z,hS,H,hH,q,hq,he⟩ := G.slope_track
  refine ⟨S,z,hS,H,hH,fun K hK f hf ht n l x hx => ?_⟩
  have h := G.center_contact q hq hf hr hT ht hK n l hx
  rw [zero_add] at h
  rw [response_eq (he n)]
  exact h

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
