import ConformalPhi4.WardBlockDifferential

/-! The log derivative of a window of translated roots. The two limits
are nested. No estimate uniform in the period has been used for an
unbounded window. -/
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

variable [NeZero P.L] (d : WardCase F U ν) (hf : HasCompactSupport f)

def windowLog (F : Dynamics.Frame A g m C B) (hf : HasCompactSupport f)
    (k i l r q : ℕ) (t : ℝ) :=
  ∑ z ∈ box 0 r, rootLog A g m hf k i l (rawChange A g m k (F.markMap k (F.velocity k))) z q t

include d in
lemma WardCase.window_derivative (k i l r : ℕ) :
    ∀ᶠ q in atTop, HasDerivAt (windowLog F hf k i l r q) (periodicWindow F hf k i l r q) 0 := by
  have h := (eventually_all_finset (box 0 r)).mpr
    (fun z _ => d.root_log hf k i l (rawChange A g m k (F.markMap k (F.velocity k))) z)
  filter_upwards [h] with q hq
  exact HasDerivAt.fun_sum hq

/-- A coarse box of radius r and its entire inverse image in the fine
grid, including the outer half-blocks. -/
def fineRadius (L r : ℕ) := L*r + L/2

lemma fine_radius_limit (P : Plan N) : Tendsto (fineRadius P.L) atTop atTop :=
  tendsto_atTop_mono (fun r => (Nat.le_mul_of_pos_left r P.odd.pos).trans
    (Nat.le_add_right _ _)) tendsto_id

lemma fine_radius_iff (P : Plan N) (r : ℕ) (z : Volume.Grid) :
    z ∈ box 0 (fineRadius P.L r) ↔ ConformalPhi4.Lattice.par P.L z ∈ box 0 r := by
  rw [mem_box,mem_box]
  refine forall_congr' fun i => ?_
  simp only [Pi.zero_apply,sub_zero]
  let L : ℤ := P.L
  let y := ConformalPhi4.Lattice.par P.L z i
  have hp : 0 < L := by unfold L; exact_mod_cast P.odd.pos
  have he : 2 * |z i - L*y| ≤ L-1 := par_bound P.odd (z i)
  have hh : 2*(↑(P.L/2):ℤ) = L-1 := by
    obtain ⟨a,ha⟩ := P.odd
    unfold L; omega
  have ht : (↑(fineRadius P.L r):ℤ) = L*r + ↑(P.L/2) := by
    unfold fineRadius L; rw [Nat.cast_add,Nat.cast_mul]
  rw [ht]
  change _ ↔ |y| ≤ (r:ℤ)
  constructor
  · intro h
    have ht' := abs_sub_abs_le_abs_sub (L*y) (z i)
    rw [abs_sub_comm (L*y),abs_mul,abs_of_pos hp] at ht'
    by_contra! h'
    have h₁ : L*((r:ℤ)+1) ≤ L*|y| := mul_le_mul_of_nonneg_left h' hp.le
    linarith
  intro h
  have ht' := abs_sub_abs_le_abs_sub (z i) (L*y)
  rw [abs_mul,abs_of_pos hp] at ht'
  linarith [mul_le_mul_of_nonneg_left h hp.le]

def windowDiff (F : Dynamics.Frame A g m C B) (hf : HasCompactSupport f)
    (k i l r q : ℕ) (t : ℝ) :=
  windowLog F hf k (i+1) l (fineRadius P.L r) q t - windowLog F hf (k+1) i l r q t

theorem WardCase.windowDiff_limit (k i l : ℕ) :
    Tendsto (fun r => limUnder atTop (fun q => deriv (windowDiff F hf k i l r q) 0))
      atTop (𝓝 (d.bulkAt hf k (i+1) l - d.bulkAt hf (k+1) i l)) := by
  refine (((d.iterated_limit hf k (i+1) l).comp (fine_radius_limit P)).sub
    (d.iterated_limit hf (k+1) i l)).congr fun r => ?_
  have h₁ := d.window_limit hf k (i+1) l (fineRadius P.L r)
  have h₂ := d.window_limit hf (k+1) i l r
  simp only [Function.comp_apply,h₁.limUnder_eq,h₂.limUnder_eq]
  symm
  apply Tendsto.limUnder_eq
  refine (h₁.sub h₂).congr' ?_
  filter_upwards [d.window_derivative hf k (i+1) l (fineRadius P.L r),
    d.window_derivative hf (k+1) i l r] with q hq hq'
  exact (hq.fun_sub hq').deriv.symm

/-- A quantitative estimate on the two finite gases suffices. Both
thresholds may depend on all the stated depths. In particular q may
depend on the fixed observation radius. -/
def FiniteComparison (F : Dynamics.Frame A g m C B) :=
  ∀ (p : Test) (hp : HasCompactSupport p) (k i l : ℕ) (δ : ℝ), 0 < δ →
    ∀ᶠ r in atTop, ∀ᶠ q in atTop, |deriv (windowDiff F hp k i l r q) 0| ≤ δ

theorem WardCase.step_iff_finite : d.StepSum ↔ FiniteComparison F := by
  have h (p : Test) (hp : HasCompactSupport p) (k i l r : ℕ) :
      Tendsto (fun q => deriv (windowDiff F hp k i l r q) 0) atTop
        (𝓝 (limUnder atTop (fun q => deriv (windowDiff F hp k i l r q) 0))) := by
    have h₁ := d.window_limit hp k (i+1) l (fineRadius P.L r)
    have h₂ := d.window_limit hp (k+1) i l r
    have ht := (h₁.sub h₂).congr' (f₂ := fun q => deriv (windowDiff F hp k i l r q) 0)
      (by
        filter_upwards [d.window_derivative hp k (i+1) l (fineRadius P.L r),
          d.window_derivative hp (k+1) i l r] with q hq hq'
        exact (hq.fun_sub hq').deriv.symm)
    rwa [ht.limUnder_eq]
  constructor
  · intro hs p hp k i l δ hδ
    obtain ⟨_,he⟩ := hs p hp k i l
    rw [d.freeSum_vacuum,← velocity_next] at he
    have ht := (d.windowDiff_limit hp k i l).abs
    rw [bulkAt,bulkAt,he,sub_self,abs_zero] at ht
    filter_upwards [ht.eventually_lt_const hδ] with r hr
    exact (h p hp k i l r).abs.eventually_le_const hr
  intro hc p hp k i l
  have he : |d.bulkAt hp k (i+1) l - d.bulkAt hp (k+1) i l| ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    rw [zero_add]
    refine le_of_tendsto (d.windowDiff_limit hp k i l).abs ?_
    filter_upwards [hc p hp k i l δ hδ] with r hr
    exact le_of_tendsto (h p hp k i l r).abs hr
  refine ⟨0,?_⟩
  rw [zero_smul,add_zero,← velocity_next]
  exact sub_eq_zero.mp (abs_nonpos_iff.mp he)

end
end ConformalPhi4.Limit

namespace ConformalPhi4.Flow.FC
open DCutoff Volume BMS Limit

theorem theoremDWardFamily_of_finite (H : BMSEstimates)
    (h : ∀ {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
      [NeZero P.L] {ε g μ C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g μ C B}
      {U : PairPlan P} {ν : Law}, WardCase F U ν → FiniteComparison F) :
    TheoremDWardFamily := by
  refine theoremDWardFamily_of_step H ?_
  intro D ρ N P ε g μ C B A F U ν d
  let : NeZero P.L := ⟨P.odd.pos.ne'⟩
  exact d.step_iff_finite.mpr (h d)

end ConformalPhi4.Flow.FC
