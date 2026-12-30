import ConformalPhi4.WardBlockCoarse

/-! Exact integration at a nearby state, before differentiation. All
counterterms, the uncovered potential and the activity move together. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins Cluster
open Dynamics FSp JetN
set_option maxHeartbeats 185000
set_option maxRecDepth 1400
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g m C B}
  {a : ℕ} [NeZero a] {n : ℕ} {y : Blk} {X : Finset Blk}
variable {p : A.S.rg.Point} (hp : A.S.rg.Adm (A.S.rg.input p)) {φ : Sm}
    (ha : 29 ≤ a) (hφ : φ ∈ periodicSet a)

variable [NeZero P.L]
local instance (priority := high) wholeVelocityEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _

def lineCost (P : Plan N) (b : ℝ) := P.CL * b^(1/2:ℝ) + P.A * b^(3/4-ηB)

omit [NeZero P.L] in
lemma lineCost_nn (A : D.Dynamics P ε) : 0 ≤ lineCost P (D.center P.L ε) := by
  have := P.Cp; have := P.Ap; have := A.S.pos
  unfold lineCost; positivity

variable (he : P.A*ε ≤ 1) (hw : FiniteKernel (A.S.rg.input p).w)

include hp he hw in
omit [NeZero P.L] in
lemma stateK_bound : large A 0 0 P.κ (stateK A p) ≤ ENNReal.ofReal (lineCost P (D.center P.L ε)) := by
  let u := A.S.rg.input p
  let Q := fun X (φ : BMS.Field A.S.rg.σ A.S.rg.hσ X) =>
    localQ P.L 0 u.g (A.J.D.C:E3 → ℝ) u.w φ *
      Complex.exp (-potential Set.univ u.g u.m ((A.J.D.C:E3 → ℝ) 0) φ)
  have hq (X) (hx : IsPoly P.L 0 X) : Regular (Q X) := by
    have ht := A.trace_bound hx.2
    exact (ht.localQ_regular 0 u.g hw (A.bounded_C X)).mul
      (ht.potential_regular MeasurableSet.univ _ _ _).neg.exp
  have hr : InCouplingRange P.A (D.center P.L ε) (1/6) u.g u.m :=
    ⟨hp.couplings.1,hp.couplings.2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge A.S.pos (A.S.range.2.trans he) (by norm_num)) P.Ap.le)⟩
  obtain ⟨hf,_⟩ := A.local_est.qBound 0 u.g u.m u.w hr hp.kernels
  have := P.Cp; have := P.Ap; have := A.S.pos
  rw [lineCost,ENNReal.ofReal_add (by positivity) (by positivity)]
  let F := fun X (f : BMS.Field A.S.rg.σ A.S.rg.hσ X → ℂ) => fieldNorm A.S.rg.h P.κ f
  unfold large globalFieldNorm
  refine le_trans (b := polymerNorm P.L 0 0 ((fun X => F X (Q X)) + (fun X => F X (u.R X))))
    (polymerNorm_mono_poly fun X hx => ?_)
    ((polymerNorm_add_le _ _ _ _ _).trans (add_le_add hf hp.activity))
  obtain ⟨U,hU⟩ := hq X hx
  obtain ⟨V,hV⟩ := hp.regular X hx
  change fieldNorm _ _ (fun φ => Q X φ + u.R X φ) ≤ F X (Q X) + F X (u.R X)
  change V.toFun = u.R X at hV
  rw [← hU,← hV]
  exact fieldNorm_add_le _ _ U V

include hp ha he hw in
omit [NeZero P.L] in
lemma state_chart_bound :
    NormBound A P.κ (chartField a (a/3) A (stateK A p)) (lineCost P (D.center P.L ε)) :=
  chartField_bound (A := A) (by omega) (stateK_regular hp hw)
    (stepInputK_supported _ hp.support) _ (lineCost_nn A) (stateK_bound (A := A) hp he hw)

variable (room : MarkRoom A) (hε : P.A*ε ≤ P.cL) (hc : A.Critical g m)

include ha hp hw room hε hc in
theorem patch_controlled (k : ℕ) : Controlled P.κ (patchedK A g m k p a) := by
  have h₁ := state_chart_bound (A := A) hp ha room.small hw
  have h₂ := state_chart_bound (A := A) (hc.adm k) ha room.small (hc.finite k)
  have h₃ := (h₁.minus h₂).controlled
  have hh : chartField a (a/3) A (stateK A p - A.bulkInput g m k) =
      chartField a (a/3) A (stateK A p) - chartField a (a/3) A (stateK A (A.path g m k)) := by
    funext Y ζ
    simp only [chartField,Pi.sub_apply]
    split
    · rfl
    simp
  rw [patchedK,hh]
  exact (torusK_controlled hc k room.triple hε ha).add h₃

include ha hp hφ hw room hε hc in
theorem patch_admissible (k : ℕ) :
    (stateSlice a A p φ).Admissible (lawAt A a)
      (inNoise (L := P.L) ε φ (patchedK A g m k p (a*P.L))) := by
  have ha' := ha.trans (Nat.le_mul_of_pos_right a P.odd.pos)
  have h := (patch_controlled hp ha' hw room hε hc k).mono (by linarith [P.κp] : P.κ ≤ 2*P.κ)
  have hi := (h.unweighted (A := A) (r := fun _ => 1)
    (fun _ => le_rfl)).admissible ha hc k room.triple (powers_one A a) hφ
  refine ⟨hi.1,fun S hS I _ => ?_⟩
  have h₁ := hi.2 S hS ∅ (empty_subset _)
  rw [prod_empty,mul_one] at h₁
  exact Integrable.mul_of_top_left h₁ (finite_product I _
    (fun i _ => Slice.initial_bounded P.odd (state_pos (A := A) hp) i))

def stateVac (A : D.Dynamics P ε) (a : ℕ) [NeZero a] (p : A.S.rg.Point) :=
  (stateSlice a A p 0).total

def stateDensity (A : D.Dynamics P ε) (p : A.S.rg.Point) (w : Sequence) : Cylinder :=
  fun a _ ψ => Z (stateSite a A p ψ) (atField (w a) ψ)

omit [NeZero P.L] in
lemma stateVac_eq (A : D.Dynamics P ε) (a : ℕ) [NeZero a] (p : A.S.rg.Point) (φ : Sm) :
    (stateSlice a A p φ).total = stateVac A a p := by
  simp only [stateVac,Slice.total,Slice.vac,stateSlice,Slice.initial]

lemma patched_eval (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (p : A.S.rg.Point) (φ : Sm) :
    (stateSlice a A p φ).output (lawAt A a) (inNoise (L := P.L) ε φ (patchedK A g m k p (a*P.L))) =
      atField (patchedOutput A g m k p a) φ := by
  funext Y; rfl

include ha hp hφ hw room hε hc in
theorem patch_step (k : ℕ) :
    integrate P.L (scalingDimension ε) (lawAt A a)
        (stateDensity A p (patchedK A g m k p) (a*P.L)) φ =
      stateVac A a p * stateDensity A (A.J.flow.f p) (patchedOutput A g m k p) a φ := by
  have h := Slice.step (by omega) (by exact_mod_cast P.L1) (lawAt_spec A a)
    (Slice.initial_local P.odd) (patch_admissible hp ha hφ hw room hε hc k)
  let s := stateSlice a A p φ
  let K := inNoise (L := P.L) ε φ (patchedK A g m k p (a*P.L))
  have hu (ζ : Sm) : (fun i => s.fine i ζ) =
      stateSite (a*P.L) A p (down P.L ε φ + ζ) :=
    funext fun _ => Slice.initial_fine _ _
  change (∫ ζ, Z s.fine K ζ ∂lawAt A a) = s.total * Z s.coarse (s.output _ K) at h
  have hv : s.coarse = _ := state_coarse (A := A) hp ha hφ
  erw [hv,stateVac_eq A a p φ,patched_eval A g m k p φ] at h
  simp_rw [Z_eval,hu] at h
  unfold integrate stateDensity blend
  rw [pow_one]
  exact h

end
end ConformalPhi4.Volume
