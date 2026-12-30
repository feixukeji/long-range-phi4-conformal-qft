import ConformalPhi4.WardBlockOrigin

/-! Responses of rooted insertions at intermediate scales. Moving the
insertion by one fine cell moves the test by the reciprocal remaining
scale. A propagated unit has zero response, even before summing. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal ComplexConjugate
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume BMS Dynamics Tiling Classical FSp
open BMS.Wick Dynamics.Frame
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m B C : ℝ} {A : D.Dynamics P ε}
  {U : PairPlan P} {F : Dynamics.Frame A g m C B} {ν : Law}
  {y : Blk} {X : Finset Blk} {n l r : ℕ} {f : Test}

open Initial (gridPoint recenter recenter_test grid_reach)
open Dichotomy

def forwardFree (F : Dynamics.Frame A g m C B) (k : ℕ) : ℕ → Module.End ℝ A.RealV
  | 0 => LinearMap.id
  | i+1 => (F.freeR (k+i)).comp (forwardFree F k i)

lemma free_value (F : Dynamics.Frame A g m C B) (k i : ℕ) (v : A.RealV) :
    (forwardFree F k i v).val.val = Initial.propagate A g m k 0 v.val.val i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [forwardFree,LinearMap.comp_apply,F.free_formula,ih,Initial.propagate,Frame.source_zero]; rfl

lemma free_start (F : Dynamics.Frame A g m C B) (k i : ℕ) (v : A.RealV) :
    forwardFree F k (i+1) v = forwardFree F (k+1) i (F.freeR k v) := by
  apply Subtype.ext
  apply Subtype.ext
  rw [free_value,free_value,F.free_formula,propagate_first,show BoxStep.nextSource (P.L:ℝ) (scalingDimension ε) 0 = 0 by ext; simp [BoxStep.nextSource]]

lemma free_origin (F : Dynamics.Frame A g m C B) (i : ℕ) (v : A.RealV) :
    forwardFree F 0 i v = F.pointFlow v i := by
  apply Subtype.ext
  apply Subtype.ext
  rw [free_value,F.pointFlow_eq]

lemma free_unit (F : Dynamics.Frame A g m C B) (k i : ℕ) :
    forwardFree F k i (F.unitR k) = F.neutral k i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [forwardFree,LinearMap.comp_apply,ih,F.neutral_step]

def displacement (P : Plan N) (i : ℕ) (z : Volume.Grid) := ((P.L:ℝ)^i)⁻¹ • gridPoint z

lemma displacement_reach (P : Plan N) (i l : ℕ) (z : Volume.Grid) :
    Abstract.reach P.L ‖displacement P i z‖ l =
      Abstract.reach P.L ‖gridPoint z‖ (i+l) := by
  have h := zero_lt_one.trans P.L1
  unfold Abstract.reach displacement
  rw [norm_smul,Real.norm_of_nonneg (by positivity),pow_add,← div_eq_inv_mul,← div_mul_eq_div_div]

variable (d : WardCase F U ν) (hf : HasCompactSupport f)
def WardCase.rootForm (d : WardCase F U ν) {f : Test} (hf : HasCompactSupport f)
    (k i l : ℕ) (z : Volume.Grid) : A.RealV →ₗ[ℝ] ℝ :=
  (atSourcePoint A g m d.lin (k+i) l f (chooseBox f hf) (displacement P i z)).comp
    (forwardFree F k i)

lemma WardCase.root_bound (k i l : ℕ) (v : A.RealV) (z : Volume.Grid) :
    let b := chooseBox f hf
    ‖d.rootForm hf k i l z v‖ ≤ fixedPrice D U C b.R b.M (Volume.mass (f ∘ euclid)) b.r l *
      Anchored.size (forwardFree F k i v).val * Abstract.reach P.L ‖gridPoint z‖ (i+l) := by
  intro b
  rw [Real.norm_eq_abs,← displacement_reach,mul_right_comm]
  exact d.ctx.fixed_read b.radius le_rfl b.bounded d.floor (k+i) l _ _

lemma WardCase.root_summable (k i l : ℕ) (v : A.RealV) :
    Summable fun z => d.rootForm hf k i l z v :=
  Summable.of_norm_bounded ((grid_reach P (i+l)).mul_left _) (d.root_bound hf k i l v)

lemma WardCase.root_unit (k i l : ℕ) (z : Volume.Grid) :
    d.rootForm hf k i l z (F.unitR k) = 0 := by
  let x := displacement P i z
  let b := chooseBox f hf
  let u := recenter f hf x
  have he := (recenter_test b.bounded x).encloses b.radius
  have hd : MobileSource.den A g m (k+i) l b.r (-x) u ≠ 0 := by
    have hv := d.floor b.bounded b.radius (k+i) l x
    change 1 ≤ _ * |MobileSource.den A g m (k+i) l b.r (-x) u| at hv
    intro h; rw [h,abs_zero,mul_zero] at hv; linarith
  rw [rootForm,LinearMap.comp_apply,free_unit]
  exact reading_neutral d.ready.1 d.ready.2.1 d.ready.2.2.1 (recenter_compact hf x)
    he d.ctx (k+i) l k i rfl hd

def WardCase.freeSum (d : WardCase F U ν) {f : Test} (hf : HasCompactSupport f)
    (k i l : ℕ) : A.RealV →ₗ[ℝ] ℝ where
  toFun v := ∑' z, d.rootForm hf k i l z v
  map_add' u v := by
    simp only [map_add]
    exact (d.root_summable hf k i l u).tsum_add (d.root_summable hf k i l v)
  map_smul' c v := by simp [tsum_mul_left]

lemma WardCase.freeSum_unit (k i l : ℕ) :
    d.freeSum hf k i l (F.unitR k) = 0 := by simp [freeSum,d.root_unit]

lemma WardCase.freeSum_vacuum (k i l : ℕ) (v : A.RealV) (c : ℝ) :
    d.freeSum hf k i l (v+c • F.unitR k) = d.freeSum hf k i l v := by
  rw [map_add,map_smul,d.freeSum_unit,smul_zero,add_zero]

def WardCase.bulkAt (d : WardCase F U ν) {f : Test} (hf : HasCompactSupport f) (k i l : ℕ) :=
  d.freeSum hf k i l (F.markMap k (F.velocity k))

lemma WardCase.bulkAt_initial (n l : ℕ) :
    d.bulkAt hf 0 n l = ∫ x, spatialField A g m d.data.gaussian f n l x := by
  have ht := (d.origin_sum hf n l).tsum_eq
  rw [← ht,bulkAt,velocity_eq]
  refine tsum_congr fun z => ?_
  rw [rootForm,LinearMap.comp_apply,free_origin,zero_add]
  rfl

lemma WardCase.bulkAt_final (n l : ℕ) :
    d.bulkAt hf n 0 l = F.canonicalJ n l f := by
  rw [← (d.ctx.bulk_sum d.floor d.lin n l f hf).tsum_eq,bulkAt,velocity_eq]
  refine tsum_congr fun z => ?_
  rw [rootForm,LinearMap.comp_apply,displacement,pow_zero,inv_one,one_smul,
    blockResponse_eq d.lin n l hf]
  rfl

lemma velocity_next (F : Dynamics.Frame A g m C B) (k : ℕ) :
    F.velocity (k+1) = F.critical.tangent k (F.velocity k) := by
  rw [velocity_eq,velocity_eq]; rfl

/-- The vacuum contribution can be removed with an arbitrary coefficient
at each step. The incoming marks and the outgoing mark are read with the
same total number of shells and the corresponding physical grid spacing. -/
def WardCase.StepSum (d : WardCase F U ν) :=
  ∀ (f : Test) (hf : HasCompactSupport f) (k i l : ℕ),
    ∃ c : ℝ, d.freeSum hf k (i+1) l (F.markMap k (F.velocity k)) =
      d.freeSum hf (k+1) i l (F.markMap (k+1) (F.critical.tangent k (F.velocity k)) +
        c • F.unitR (k+1))

lemma WardCase.bulkAt_eq (h : d.StepSum) (k i l : ℕ) :
    d.bulkAt hf k i l = F.canonicalJ (k+i) l f := by
  induction i generalizing k with
  | zero => exact d.bulkAt_final hf k l
  | succ i ih =>
    obtain ⟨c,hc⟩ := h f hf k i l
    rw [d.freeSum_vacuum,← velocity_next] at hc
    refine hc.trans ((ih (k+1)).trans ?_)
    rw [show k+1+i = k+(i+1) by omega]

theorem WardCase.block_of_step (h : d.StepSum) : BlockIdentity F d.data.gaussian := by
  intro p hp n l
  rw [← d.bulkAt_initial hp,d.bulkAt_eq hp h,zero_add]

end
end ConformalPhi4.Limit

namespace ConformalPhi4.Flow.FC
open DCutoff Volume BMS Limit

theorem theoremDWardFamily_of_step (H : BMSEstimates)
    (step : ∀ {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
      {ε g μ C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g μ C B}
      {U : PairPlan P} {ν : Law} (d : WardCase F U ν), d.StepSum) :
    TheoremDWardFamily :=
  theoremDWardFamily_of_block H (fun d => d.block_of_step (step d))

end ConformalPhi4.Flow.FC
