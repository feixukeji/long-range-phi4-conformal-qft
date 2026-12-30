import ConformalPhi4.WardBlockFiniteSum

/-! Reduction to one limit at fixed cutoff depth. No further limit of derivatives is needed. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal ComplexConjugate
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume BMS Dynamics Tiling Classical FSp
open BMS.Wick Dynamics.Frame
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m B C : ℝ} {A : D.Dynamics P ε}
  {U : PairPlan P} {F : Dynamics.Frame A g m C B} {ν : Law}
  {f : Test}
variable [NeZero P.L] (d : WardCase F U ν) (hf : HasCompactSupport f)

open MobileSource

omit [NeZero P.L] in
lemma source_box (f : Test) (hf : HasCompactSupport f) :
    Encloses (blocks (chooseBox f hf).r) f :=
  encloses_blocks (chooseBox f hf).radius (chooseBox f hf).bounded.1

omit [NeZero P.L] in
lemma fixed_offset (A : D.Dynamics P ε) (n : ℕ) :
    Confined (blocks (chooseBox f hf).r) (Initial.offset A n f) :=
  fun _ ht => source_box f hf _ (Initial.H_support D (Initial.dim_lower A) P.L1.le n f ht)

def fullResponse (A : D.Dynamics P ε) (g m : ℝ) (hf : HasCompactSupport f)
    (k i l : ℕ) (x : A.Tangent) (w : Volume.Sequence) (q : ℕ) :=
  fullRead A g m q l k i (fixed_offset hf A (k+i)).compact
    (f ∘ euclid) x w

def WardCase.TorusLimit (d : WardCase F U ν) :=
  ∀ (f : Test) (hf : HasCompactSupport f) (k i l : ℕ) (x : A.Tangent), ‖x‖ ≤ 1/10 →
    ∀ w, DerivativeLift A g m k x w →
      Tendsto (fullResponse A g m hf k i l x w) atTop
        (𝓝 (d.freeSum hf k i l (F.markMap k x)))

include d in
lemma WardCase.response_eq (k i l : ℕ) (x : A.Tangent) (hx : ‖x‖ ≤ 1/10)
    (hy : ‖F.critical.tangent k x‖ ≤ 1/10) {q : ℕ} (hq : 29 ≤ q+3) :
    fullResponse A g m hf k (i+1) l x (chartVelocity A g m k x) q =
    fullResponse A g m hf (k+1) i l (F.critical.tangent k x) (localVelocity A g m k x) q := by
  obtain ⟨room,rt,he,_⟩ := d.ready
  unfold fullResponse
  refine (congrArg (fun n => fullRead A g m q l k (i+1) (fixed_offset hf A n).compact
    (f ∘ euclid) x (chartVelocity A g m k x)) (show k+(i+1) = k+1+i by omega)).trans ?_
  exact fullRead_step hx room rt he hq (blocks_poly P.odd.pos _)
    (fixed_offset hf A (k+1+i)) (Encloses.located (source_box f hf) hf) F l k i hy

theorem WardCase.step_of_torus (h : d.TorusLimit) : d.StepSum := by
  intro p hp k i l
  obtain ⟨c,hc,hx,ht⟩ := common_scale F k
  let x := c • F.velocity k
  have hy : F.critical.tangent k x = c • F.velocity (k+1) := by
    rw [velocity_next,map_smul]
  have hy₀ : ‖F.critical.tangent k x‖ ≤ 1/10 := by rw [hy]; exact ht
  have hu := h p hp k (i+1) l x hx _ (chartVelocity_lift F hx k)
  have hv := h p hp (k+1) i l (F.critical.tangent k x) hy₀ _
    (localVelocity_lift F.critical hx d.ready.1 k)
  have eq := tendsto_nhds_unique (hu.congr' (f₂ := fullResponse A g m hp (k+1) i l
      (F.critical.tangent k x) (localVelocity A g m k x)) (by
        filter_upwards [eventually_ge_atTop 26] with q hq using
          d.response_eq hp k i l x hx hy₀ (by omega))) hv
  rw [hy] at eq
  simp only [x,map_smul,smul_eq_mul] at eq
  refine ⟨0,?_⟩
  rw [zero_smul,add_zero,← velocity_next]
  exact (mul_left_cancel₀ hc.ne' eq)

end
end ConformalPhi4.Limit

namespace ConformalPhi4.Flow.FC
open DCutoff Volume BMS Limit

theorem theoremDWardFamily_of_torus (H : BMSEstimates)
    (lim : ∀ {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
      [NeZero P.L] {ε g μ C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g μ C B}
      {U : PairPlan P} {ν : Law} (d : WardCase F U ν), d.TorusLimit) :
    TheoremDWardFamily := by
  refine theoremDWardFamily_of_step H ?_
  intro D ρ N P ε g μ C B A F U ν d
  let : NeZero P.L := ⟨P.odd.pos.ne'⟩
  exact d.step_of_torus (lim d)

end ConformalPhi4.Flow.FC
