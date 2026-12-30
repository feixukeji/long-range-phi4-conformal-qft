import ConformalPhi4.WardMobileContact
import ConformalPhi4.WardRecenterTest

/-! Both parities on the tiling centered at the point. The mass and
all other constants are chosen before the translation and the cutoffs. -/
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
open MobileSource
variable {F} (G : Context F U) (H : MobileLaws A g m)
  (hR : RegionSmall P B ε)

def MobileFloor (A : D.Dynamics P ε) (g m : ℝ) : Prop :=
  ∀ {R M : ℝ} {r : ℕ} {f : Test}, ∀ h : BoundedTest R M f, R+2 ≤ (r:ℝ) →
    ∀ n l x, 1 ≤ floorPrice D R M *
      |den A g m n l r (-x) (recenter f h.compact x)|

def atPoint (A : D.Dynamics P ε) (g m : ℝ) (r : ℕ) (f : Test) (hf : HasCompactSupport f)
    (w : ℕ → A.RealV) (n l : ℕ) (x : R3) :=
  reading A g m n l r (-x) (recenter f hf x) (w n)

def Track.tail (q : Track F k odd) (n : ℕ) : Track F (k+n) odd where
  v i := q.v (n+i)
  α i := q.α (n+i)
  parity i := q.parity _
  zero i := q.zero _
  step i := by
    rw [Nat.add_assoc k n i]
    exact q.step (n+i)

theorem Track.at_zero (q : Track F 0 odd) (h : q.Fits b) (n : ℕ) :
    ∃ V : Track F n odd, V.v 0 = q.v n ∧ V.Fits (fun i => b (n+i)) := by
  have e : ∃ V : Track F (0+n) odd, V.v 0 = q.v n ∧ V.Fits (fun i => b (n+i)) :=
    ⟨q.tail n,rfl,fun i => h (n+i)⟩
  rwa [zero_add] at e

variable (hD : MobileFloor A g m) (hf : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ))

include G H hR hD hf hr in
theorem Context.mobile_runs (orbit : ℕ → ℝ) {a : ℝ} (ha : 0 ≤ a) (w : ℕ → A.RealV)
    (hp : ∀ n, ∃ q : Track F n odd, q.v 0 = w n ∧ q.Fits (fun i => a * orbit (n+i))) :
    Abstract.Runs P.L (scalingDimension ε) odd orbit
      (atPoint A g m r f hf.compact w) := by
  let T := mass (f ∘ euclid)
  let K := max (mobileTotal D U C M T r) (floorPrice D R M)
  have hT : 0 ≤ T := integral_nonneg fun _ => abs_nonneg _
  have hs (x : R3) : MobileSetup F U R M T K r (-x) (recenter f hf.compact x) :=
    G.mobile_setup H hR (recenter_test hf x) hr hT (recenter_mass f hf.compact x).le (le_max_left _ _)
  refine ⟨K,a,(hs 0).budget,ha,fun n l x => ?_⟩
  obtain ⟨V⟩ := (hs x).trajectory n
  obtain ⟨q,hq,hb⟩ := hp n
  have hd := (hD hf hr n l x).trans
    (mul_le_mul_of_nonneg_right (le_max_right (mobileTotal D U C M T r) _) (abs_nonneg _))
  have hc := contactRun (hs x) V q hb l hd
  refine ⟨V.c,V.b,V.e,V.source,V.start,?_⟩
  have he := Nonempty.intro hc
  rw [norm_neg,hq] at he
  exact he

include G H hR hD hf hr in
theorem Context.track_runs (orbit : ℕ → ℝ) {a : ℝ} (ha : 0 ≤ a) (q : Track F 0 odd)
    (hp : q.Fits (fun i => a * orbit i)) :
    Abstract.Runs P.L (scalingDimension ε) odd orbit
      (atPoint A g m r f hf.compact q.v) :=
  G.mobile_runs H hR hD hf hr orbit ha q.v (q.at_zero hp)

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
