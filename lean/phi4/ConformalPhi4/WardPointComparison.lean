import ConformalPhi4.WardDefectIntegral

/-! Use the same canonical source and budget for either summand of
the defect and then scale the insertion for a dominated response. -/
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
variable {F} (G : Context F U) {a : ℝ} (hy : y.lev = 0)
  {u : RealAt A y} (hp : Parity A (PairPlan.sign odd) u.val.val) (hs : Spare u.val a)

def witnessed (P : Plan N) (ε K H : ℝ) (orbit : ℕ → ℝ) (odd : Bool)
    (n l : ℕ) (x : R3) (Y : ℝ) :=
  ∃ c b e : ℕ → ℝ, Abstract.Source K (Abstract.shell P.L (scalingDimension ε))
      (Abstract.rate P.L (scalingDimension ε)) c b e ∧ |c 0| + b 0 ≤ K ∧
    Nonempty (Abstract.Contact K (Abstract.shell P.L (scalingDimension ε))
      (Abstract.rate P.L (scalingDimension ε)) P.L ‖x‖ odd l c b e (fun i => H*orbit (n+i)) Y)

lemma witnessed.dominated {H H' p q d : ℝ} {orbit : ℕ → ℝ}
    (hw : witnessed P ε K H orbit odd n l x p) (hb : Abstract.Budget K σ ρ₀)
    (ho : ∀ n, 0 ≤ orbit n) (hH : 0 ≤ H) (hd : 0 ≤ d) (hp : |q| ≤ d*|p|) (he : d*H ≤ H') :
    witnessed P ε K H' orbit odd n l x q := by
  obtain ⟨c,b,e,h,h₀,⟨W⟩⟩ := hw
  obtain ⟨a,ha,ha'⟩ : ∃ a, |a| ≤ d ∧ a*p = q := by
    by_cases h : p = 0
    · have hz : |q| ≤ 0 := by simpa [h] using hp
      exact ⟨0,by simpa using hd,by rw [abs_nonpos_iff.mp hz,zero_mul]⟩
    exact ⟨q/p,by rw [abs_div]; exact (div_le_iff₀ (abs_pos.mpr h)).mpr hp,div_mul_cancel₀ _ h⟩
  refine ⟨c,b,e,h,h₀,?_⟩
  rw [← ha']
  refine ⟨W.rescale hb h a (fun i => ?_)⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right ha hH).trans he) (ho _)

variable (S : ContactSetup F U T 1 K R M r f)

include S G hp hs in
theorem ContactSetup.bare_witness (l : ℕ) {n : ℕ} {x : R3}
    (hx : y = bareAnchor P.L n x) (h₁ : 1 ≤ K*|SourcePath.den A g m n l r f|) :
    witnessed P ε K a (fun i => rawRate C ^ i) odd n l x
      (insertionValue A g m n l r f u.val.val) := by
  subst y
  obtain ⟨V,hv,hv'⟩ := G.marched (y := bareAnchor P.L n x) rfl hp hs n
  rw [response_eq hv]
  exact PointPath.actual_contact S V (scaled_cube P.odd (bare_cube P.L n x)) l hv' h₁

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
