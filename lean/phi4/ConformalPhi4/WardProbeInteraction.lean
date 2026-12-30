import ConformalPhi4.WardProbePolynomial
import ConformalPhi4.WardProbeMoment

/-! Dropping the potential in the entire zeroth order integrand. -/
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

lemma jet_value {s : ℕ} {hs : 2 ≤ s} {X : Finset Blk}
    (K : BMS.Field s hs X → ℂ) (h : ℝ) (φ : BMS.Field s hs X) : ENNReal.ofReal ‖K φ‖ ≤ fieldJet h K φ := by
  have hjet : ENNReal.ofReal ‖K φ‖ ≤ sharp (directionNorm s hs X) (iteratedFDeriv ℝ 0 K φ) := by
    unfold sharp
    have hsup := le_iSup (fun f : Fin 0 → {u : BMS.Field s hs X // directionNorm s hs X u ≤ 1} =>
      ENNReal.ofReal ‖iteratedFDeriv ℝ 0 K φ (fun i => (f i).val)‖) (fun i => Fin.elim0 i)
    simpa only [iteratedFDeriv_zero_apply] using hsup
  refine hjet.trans ?_
  unfold fieldJet activityJet
  have ha := single_le_sum
    (f := fun n => ENNReal.ofReal (h ^ n / n.factorial) *
      sharp (directionNorm s hs X) (iteratedFDeriv ℝ n K φ))
    (fun _ _ => zero_le) (show 0 ∈ range 10 by decide)
  simpa using ha


include F hX in
lemma potential_cap (n : ℕ) (φ : VX) :
    ‖Complex.exp (-potentialAt A g m n X φ)‖ ≤ 2^X.card := by
  have h := (A.local_est.stability X 0 hX.2 (blockRegion X) (region_meas _)
    (Set.Subset.refl _) _ _ (F.critical.couplings F.small.1.1 n)).1
  rw [potential_full] at h
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]
  exact (jet_value (fun ψ => Complex.exp (-potentialAt A g m n X ψ)) A.S.rg.t φ).trans
    ((h φ).2.trans (pow_le_pow_right₀ (by norm_num) (card_filter_le _ _)))

lemma exponential_error {V : ℂ} {b : ℝ} (hb : 0 ≤ b) (h : ‖Complex.exp V‖ ≤ b) :
    ‖Complex.exp V - 1‖ ≤ (2+b)*‖V‖ := by
  rcases le_total ‖V‖ 1 with hv|hv
  · exact (Complex.norm_exp_sub_one_le hv).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  exact (norm_sub_le _ _).trans (le_trans (by rw [norm_one]; linarith : ‖Complex.exp V‖+‖(1:ℂ)‖ ≤ 2+b)
    (le_mul_of_one_le_right (by positivity) hv))

def fieldPrice (P : Plan N) (k : ℕ) := 100 * (2+(2:ℝ)^k) * k * couplingPrice P

lemma fieldPrice_nn (P : Plan N) (k : ℕ) : 0 ≤ fieldPrice P k := by
  have := couplingPrice_pos P
  unfold fieldPrice; positivity

def scalarAt (A : D.Dynamics P ε) (f : Test) (n : ℕ) (p : Option Power) (ζ : Sm) :=
  probeScalar p ((A.J.D.C:E3 → ℝ) 0) ((ζ : E3 → ℝ) 0 + (offset A n f : E3 → ℝ) 0)

include hf hx in
lemma scalar_at_bound (A : D.Dynamics P ε) (n : ℕ) (ζ : Sm) :
    |scalarAt A f n p ζ| ≤ 10 * polyRadius A M X ζ^4 := by
  obtain ⟨hs,hk,hd⟩ := poly_radius hf A n X ζ
  unfold scalarAt
  rw [← shifted_value hx A n f ζ]
  exact scalar_bound p hs ((c_bound A).trans hk)
    ((trace_le_direction _ _ _ origin_cube).trans hd)

include F hf hx hX in
theorem interaction_point (n : ℕ) (ζ : Sm) :
    ‖F.bareProbe X n p X (shifted A X n f ζ) - (scalarAt A f n p ζ:ℂ)‖ ≤
      fieldPrice P X.card * ε * polyRadius A M X ζ^8 := by
  obtain ⟨hs,hk,hd⟩ := poly_radius hf A n X ζ
  have hi := (exponential_error (by positivity) (potential_cap (F := F) hX n (shifted A X n f ζ)))
  rw [norm_neg] at hi
  have ht := hi.trans (mul_le_mul_of_nonneg_left (small_potential (F := F) n _ hs hk hd)
    (by positivity))
  rw [bare_probe_at (F := F) hx,shifted_value]
  unfold scalarAt
  rw [← mul_sub_one,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul (scalar_at_bound hf hx p A n ζ) ht (norm_nonneg _) (by positivity)).trans_eq ?_
  unfold fieldPrice
  ring

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
