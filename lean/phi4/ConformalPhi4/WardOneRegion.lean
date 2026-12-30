import ConformalPhi4.WardIsolatedTerminal

/-! The fixed-depth isolated coefficient for a test supported in one
specified polymer. The support may traverse coarse-block boundaries. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 3600000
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
open Joint FluctuationLaw
variable (hS : CleanRadius P U.src.CL U.src.cL U.src.er U.src.stepRatio ε)
  (hoff : ∀ Y, Y ≠ X → (w Y).toFun = fun _ => 0)

def uncoveredRatio (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (X : Finset Blk) :=
  let u := A.input g m n
  uncovered P.L ε A.J.D.cov u.g u.m X
      (0 : BMS.Field A.S.rg.σ A.S.rg.hσ (cover P.L X)) *
    hole A g m (n+1) (nextRegion P.L X)

def tiltedIntegral (A : D.Dynamics P ε) (j : E3 → ℝ) (X : Finset Blk) (z : Data A) :=
  ∫ ζ, (Source.factor A.J.M.P (smearSource j) 1 ζ : ℂ) *
    z X (restrictSmooth A.S.rg.σ A.S.rg.hσ X ζ) ∂A.J.M.P

include G hw hp ht hS hoff ha in
theorem Context.one_region (n : ℕ) (hb : U.charge A w ≤ ENNReal.ofReal a) :
    ‖terminal A g m (n+1) (shellImage A g m n j (values w)) -
      tiltedIntegral A j X (values w) * uncoveredRatio A g m n X‖ ≤
        U.src.clean T * ε * a := by
  obtain ⟨y,hy⟩ := hw.1.1.1
  let S := U.src
  let R := G.ready.source
  obtain ⟨K,hK,h⟩ := R.clean_source F.critical hw hy G.small hS hp.1 ht n
  let r := Source.factor A.J.M.P (smearSource j) 1
  let z := naked P.odd ε A.J.D.cov A.J.M.P (A.input g m n) K w r
  have hq := R.at_mark F.critical hw (source_noise A.J.M hp.1 ht).1 n
  have he : ∀ Y, IsPoly P.L 1 Y → Y ≠ cover P.L X → z Y = fun _ => 0 :=
    fun _ hY => naked_region_off hY hoff P.odd K r
  have hf (Y) (hY : IsPoly P.L 1 Y) : ContDiff ℝ 9 (z Y) := by
    obtain ⟨⟨_,Q⟩,⟨_,_,_,Q'⟩,_⟩ := R.orbit A
    obtain ⟨hs,hf,_⟩ := bulk_finite F.critical R.small hK
    have h' := stretched_entire (L := P.L) (e := ε) Q (by linarith [P.κp]) A.alpha_nonneg A.radius_pos
      (F.critical.couplings R.small n) Q' (factor_noise A.J.M hp.1 ht) A.S.pos hY hs hw.2.1.1
      hf hw.2.2.1 P.odd 1
    exact h'.smooth 0
  have hc := U.src.clean_pos T
  have hε := A.S.small.range.1
  have hh : Volume.star A 1 10 (oneMark A g m n j (values w) - z) ≤
      ENNReal.ofReal (S.clean T * ε * a) := by
    rw [ENNReal.ofReal_mul (mul_pos hc hε).le]
    exact h.trans (mul_le_mul_of_nonneg_left hb zero_le)
  have hz : z (cover P.L X) 0 =
      tiltedIntegral A j X (values w) * uncovered P.L ε A.J.D.cov (A.input g m n).g
        (A.input g m n).m X (0 : BMS.Field A.S.rg.σ A.S.rg.hσ (cover P.L X)) := by
    unfold z
    rw [naked_region_at (L := P.L) (e := ε) (M := A.J.M) (u := A.input g m n) hw.1 hoff P.odd K r]
    simp only [map_zero,Joint.average,add_zero]
    rfl
  have hresult := G.isolated_error hw.1 hy hq he hf (mul_nonneg (mul_pos hc hε).le ha) hh (n+1)
  rw [hz,mul_assoc] at hresult
  exact hresult

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
