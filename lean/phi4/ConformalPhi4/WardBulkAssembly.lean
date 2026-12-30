import ConformalPhi4.WardBulkFunctional

/-! The canonical bulk response: differentiate the actual finite iterate,
evaluate the resulting block insertions and exhaust the observation lattice.
The comparison with the integrated bare point function is a separate identity. -/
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
open MobileSource Dichotomy
variable {F} (G : Context F U) (floor : MobileFloor A g m)

def differential {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) (x : E) :=
  fderiv ℝ f 0 x

lemma differential_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {d : RG.DMap E E} (hd : RG.DAt f d) (x : E) :
    differential f x = Critical.forget d x := by rw [differential,hd.fderiv]; rfl

def velocity (F : Frame A g m C B) (n : ℕ) :=
  differential (RG.responsePath A.J (A.start g m) n) (initialTangent F.critical F.small)

lemma velocity_eq (F : Frame A g m C B) (n : ℕ) :
    F.velocity n = it F.critical.tangent n (initialTangent F.critical F.small) := by
  obtain ⟨d,hd,he⟩ := F.critical.tangent_iterate n
  unfold velocity
  exact (differential_apply hd _).trans (DFunLike.congr_fun he _)

def bulkBox (F : Frame A g m C B) (n l : ℕ) (f : Test) (hf : HasCompactSupport f) (r : ℕ) :=
  ∑ z ∈ box 0 r, reading A g m n l (chooseBox f hf).r (-(gridPoint z))
    (recenter f hf (gridPoint z)) (F.critical.blockMark F.small F.units rfl n (F.velocity n))

def canonicalJ (F : Frame A g m C B) (n l : ℕ) (f : Test) :=
  if hf : HasCompactSupport f then limUnder atTop (F.bulkBox n l f hf) else 0

lemma grid_exhaustion : Tendsto (box 0) atTop atTop := by
  refine tendsto_atTop.2 fun S => (eventually_all_finset S).mpr fun z _ => ?_
  have h : ∀ᶠ r : ℕ in atTop, ∀ i, |z i - (0 : Fin 3 → ℤ) i| ≤ (r:ℤ) := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [eventually_ge_atTop (z i).natAbs] with r hr
    rw [Pi.zero_apply,sub_zero,← Int.natCast_natAbs]
    exact_mod_cast hr
  exact h.mono fun _ hz => mem_box.mpr hz

variable (lin : LinearRead A g m)
include G floor in
theorem Context.bulk_sum (n l : ℕ) (f : Test) (hf : HasCompactSupport f) :
    HasSum (fun z => F.blockResponse lin n l f z
      (it F.critical.tangent n (initialTangent F.critical F.small))) (F.canonicalJ n l f) := by
  obtain ⟨w,hw,h⟩ := G.majorant floor lin l f hf
  have hi : Summable (fun z => F.blockResponse lin n l f z (F.velocity n)) :=
    Summable.of_norm_bounded (hw.mul_right ‖F.velocity n‖) fun z => h n z _
  have ht : Tendsto (F.bulkBox n l f hf) atTop
      (𝓝 (∑' z, F.blockResponse lin n l f z (F.velocity n))) := by
    refine (hi.hasSum.comp grid_exhaustion).congr (fun r => sum_congr rfl fun z _ => ?_)
    exact blockResponse_eq lin n l hf z _
  rw [canonicalJ,dif_pos hf,ht.limUnder_eq,← velocity_eq]
  exact hi.hasSum

def Context.bulk (G : Context F U) (floor : MobileFloor A g m) (lin : LinearRead A g m) :
    Abstract.Bulk A.Stable ε (bulkRate P) (bulkError P ε) F.canonicalJ where
  T := F.critical.tangent
  init := initialTangent F.critical F.small
  lam _ := A.S.rg.lam
  hyp := F.critical.tangent_hyp
  mark := F.blockResponse lin
  sum := G.bulk_sum floor lin
  majorant := G.majorant floor lin

include G floor lin in
theorem Context.mass_drift :
    let b := G.bulk floor lin
    let D := bulkDrift P ε
    let S := A.S.rg.nonmass
    0 ≤ D ∧ S (e A.Stable) = 0 ∧ D + D ≤ D * bulkRate P ∧
      ∀ i x, ‖x.2‖ ≤ |x.1| → S (b.T i x) ≤ S x + D*|x.1| := by
  exact ⟨Critical.drift_nonneg A,Critical.nonmass_zero A,Critical.drift_separation A,F.critical.drift⟩

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
