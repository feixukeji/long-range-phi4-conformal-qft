import ConformalPhi4.WardBlockUnscaled

/-! The field-dependent counterterm on an admissible input line. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins Cluster
open Dynamics FSp JetN
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g m C B}
  {a : ℕ} [NeZero a] {n : ℕ} {y : Blk} {X : Finset Blk}
variable {p : A.S.rg.Point} (hp : A.S.rg.Adm (A.S.rg.input p)) {φ : Sm}
    (ha : 29 ≤ a) (hφ : φ ∈ periodicSet a)

variable (hc : A.Critical g m) (k : ℕ) {x : A.Tangent} (hx : ‖x‖ ≤ 1/10)

def localPoly (L : ℕ) (d : ℝ) {σ : ℕ} {hσ : 2 ≤ σ} {l : Blk}
    (ψ : BMS.Field σ hσ {l}) (b : Fin 6 → ℂ) (z : E3) :=
  extractionPolynomial b ((L : ℝ) ^ (-d) * blockValue ψ ((L : ℝ)⁻¹ • z))
    (fun ν => (L : ℝ) ^ (-d-1) * blockPartial ψ ν ((L : ℝ)⁻¹ • z))

variable {L σ : ℕ} {hσ : 2 ≤ σ} {l : Blk} {i : Blk}
  (ho : Odd L) (d : ℝ) (ψ : BMS.Field σ hσ {l}) (hi : up (L := L) i = l)

include ho hi in
lemma localPoly_int (b : Fin 6 → ℂ) : IntegrableOn (localPoly L d ψ b) (cb i) := by
  let v (z : E3) := (L:ℝ)^(-d) * blockValue ψ z
  let w (ν : Fin 3) (z : E3) := (L:ℝ)^(-d-1) * blockPartial ψ ν z
  let p (z : E3) := extractionPolynomial b (v z) (fun ν => w ν z)
  have hv : ContinuousOn v (cube l.pos) :=
    continuousOn_const.mul ((fieldHasTraces ψ).1 ⟨l,mem_singleton_self _⟩ (zeroIndex 2)).1
  have hw (ν : Fin 3) : ContinuousOn (w ν) (cube l.pos) := by
    apply continuousOn_const.mul
    exact ((fieldHasTraces ψ).1 ⟨l,mem_singleton_self _⟩ _).1
  have hh : ContinuousOn p (cube l.pos) := by
    unfold p extractionPolynomial
    have hm : ContinuousOn (fun z => ∑ ν : Fin 3, b (ν.castAdd 3 + 2) *
        (v z : ℂ) * (w ν z : ℂ)) (cube l.pos) := by
      apply continuousOn_finsetSum
      intro ν _
      have h := hw ν
      fun_prop
    fun_prop
  apply IntegrableOn.mono_set _ cb_sub_cube
  apply ContinuousOn.integrableOn_compact (cube_compact i.pos)
  refine hh.comp (continuous_const_smul _).continuousOn (fun z hz => ?_)
  rw [← hi]; exact shrink_cube ho i ⟨z,hz,rfl⟩

def polyIntegral (ho : Odd L) (d : ℝ) (ψ : BMS.Field σ hσ {l})
    (hi : up (L := L) i = l) : (Fin 6 → ℂ) →ₗ[ℂ] ℂ where
  toFun b := ∫ z in cb i, localPoly L d ψ b z
  map_add' b c := by
    rw [← integral_add (localPoly_int ho d ψ hi b) (localPoly_int ho d ψ hi c)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [localPoly,extractionPolynomial,Pi.add_apply,add_mul,sum_add_distrib]
    ring
  map_smul' c b := by
    rw [RingHom.id_apply,smul_eq_mul,← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [localPoly,extractionPolynomial,Pi.smul_apply,smul_eq_mul,mul_add,mul_sum,mul_assoc]

include hc hx in
theorem counter_field_entire (W : Finset Blk) (l : Blk) (φ : Sm) :
    Differentiable ℂ (fun z => stepF₁ P.L ε A.J.D.cov A.J.M.P (diskInput A g m k x z) W l
      (restrictSmooth A.S.rg.σ A.S.rg.hσ {l} φ)) := by
  unfold stepF₁ extractF₁
  refine Differentiable.sub (Differentiable.add ?_ ?_) (counter_zero_entire hc k hx W l)
  · simp only [extractQ,diskInput,RG.line,affineInput]; fun_prop
  unfold localExtractR
  refine Differentiable.fun_sum fun Y hY => Differentiable.fun_sum fun i hi => ?_
  have h : Differentiable ℂ (fun z => stepRCoef P.L ε A.J.D.cov A.J.M.P
      (diskInput A g m k x z) Y) :=
    differentiable_pi.mpr (step_coef_entire hc k hx (mem_filter.mp hY).2.1)
  let u := restrictSmooth A.S.rg.σ A.S.rg.hσ {l} φ
  exact (polyIntegral P.odd (scalingDimension ε) u (mem_filter.mp hi).2).toContinuousLinearMap.differentiable.comp h

end
end ConformalPhi4.Volume
