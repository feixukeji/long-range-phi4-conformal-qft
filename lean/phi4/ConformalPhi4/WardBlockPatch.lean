import ConformalPhi4.WardBlockSlice

/-! Vary the ordinary activity on a chart and keep the periodic
correction elsewhere. The chart is chosen independently of the state. -/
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

variable [NeZero P.L]
local instance (priority := high) velocityPatchEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _

def patchedK (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (p : A.S.rg.Point) : Sequence :=
  fun a _ => torusK A g m n a + chartField a (a/3) A (stateK A p - A.bulkInput g m n)

def patchedOutput (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (p : A.S.rg.Point) : Sequence :=
  fun a _ Y φ => (stateSlice a A p φ).output (lawAt A a)
    (inNoise (L := P.L) ε φ (patchedK A g m n p (a*P.L))) Y

lemma patch_start (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) :
    patchedK A g m n (A.path g m n) a = torusK A g m n a := by
  funext Y ψ
  simp only [patchedK,Pi.add_apply,chartField,
    show stateK A (A.path g m n) = A.bulkInput g m n from rfl,sub_self]
  split <;> simp [evalData]

lemma output_start (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) :
    patchedOutput A g m n (A.path g m n) a = torusK A g m (n+1) a := by
  funext Y ψ
  rw [patchedOutput,patch_start,stateSlice_actual,torusK]

lemma chart_uniform (r : ℕ) :
    ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], ∀ v : Data A, Matches A
      (chartField (a*P.L) (a*P.L/3) A v) v (chart a r) (unchart a r) := by
  let U := (window r).image (blockAtLayer 1)
  have hl : ∀ x ∈ U, x.lev = 0+1 := by
    intro x hx; obtain ⟨z,_,rfl⟩ := mem_image.mp hx; rfl
  have hu : Level (kids P.L U) := by
    intro x hx
    exact Nat.succ.inj (hl _ ((mem_kids P.odd hl).mp hx))
  obtain ⟨b,hb⟩ := (window_eventually hu).exists
  filter_upwards [eventually_ge_atTop (2*r+2),eventually_ge_atTop (3*b+6)]
    with a ha ha0 _ v Y hy ψ _
  have hh := ha0.trans (Nat.le_mul_of_pos_right a P.odd.pos)
  have hc := chart_lift ha
  have he : (chart a r).image (block 1 ∘ unchart a r) = U := by
    have ht := chart_section ha (subset_refl (window r))
    rw [project_chart] at ht
    unfold U
    conv_rhs => rw [← ht,image_image]
    rfl
  have hz : Y.image (lower P.L (unchart a r)) ⊆ kids P.L U := by
    rw [← he,← children_kids P.odd hc]
    exact image_mono _ (fun i hi => mem_child_chart.mpr (hy (mem_image_of_mem _ hi)))
  have heq : project (a*P.L) (Y.image (lower P.L (unchart a r))) = Y :=
    (hc.children (by omega) P.odd (by exact_mod_cast P.L1) |>.mono
      (show Y ⊆ children P.L (chart a r) from
        fun i hi => mem_child_chart.mpr (hy (mem_image_of_mem _ hi)))).project_blocks 0
  have hs := hz.trans (hb.trans (window_mono (show b ≤ a*P.L/3 by omega)))
  have ht := chart_contains (a*P.L) hs
  have he' := chart_section (by omega : 2*(a*P.L/3)+2 ≤ a*P.L) hs
  rw [heq] at ht he'
  rw [chartField,if_pos ht,he']

variable (hc : A.Critical g m)
include hc in
lemma patch_matches (k r : ℕ) :
    ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], ∀ p : A.S.rg.Point, Matches A
      (patchedK A g m k p (a*P.L)) (stateK A p) (chart a r) (unchart a r) := by
  filter_upwards [chart_uniform (A := A) r,eventually_ge_atTop 29,eventually_ge_atTop (2*r+2)]
    with a h ha hl _ p Y hY ψ hψ
  have hu := (chart_lift hl).matches_bulk ha hc k Y hY ψ hψ
  rw [patchedK,Pi.add_apply,Pi.add_apply,hu,h _ Y hY ψ hψ]
  simp only [evalData,Pi.sub_apply,add_sub_cancel]

include hp in
omit [NeZero P.L] in
lemma stateK_regular (hw : FiniteKernel (A.S.rg.input p).w) (X : Finset Blk) :
    Regular (stateK A p X) := by
  by_cases hx : IsPoly P.L 0 X
  · have ht := A.trace_bound hx.2
    have hq := ht.localQ_regular (L := P.L) 0 (A.S.rg.input p).g hw (A.bounded_C X)
    exact (hq.mul (ht.potential_regular MeasurableSet.univ _ _ _).neg.exp).add (hp.regular X hx)
  have hz := stepInputK_supported (A.J.D.C:E3 → ℝ) (u := A.S.rg.input p) hp.support
  rw [show stateK A p X = fun _ => 0 from funext (hz _ hx)]
  exact Regular.const _

include hp ha in
lemma patch_supported (g m : ℝ) (k : ℕ) (hc : A.Critical g m) :
    Supported (patchedOutput A g m k p a) := by
  have hs : SupportedOnPolymers P.L 0 (stateK A p - A.bulkInput g m k) := by
    intro Y hY ψ
    have h₁ := stepInputK_supported (A.J.D.C:E3 → ℝ) (u := A.S.rg.input p) hp.support
    have h₂ := stepInputK_supported (A.J.D.C:E3 → ℝ) (u := A.input g m k) (hc.adm k).support
    exact sub_eq_zero.mpr ((h₁ Y hY ψ).trans (h₂ Y hY ψ).symm)
  have h : 2*(a*P.L/3)+2 ≤ a*P.L := by have := ha.trans (Nat.le_mul_of_pos_right a P.odd.pos); omega
  have hk := chartField_supported (A := A) h hs
  intro Y hY
  funext ψ
  rw [patchedOutput]
  apply Slice.output_supported _ _ (by exact_mod_cast P.L1) _ Y hY
  intro Z hz
  funext ζ
  rw [inNoise,patchedK,Pi.add_apply,torusK_supported A g m k Z hz,hk Z hz,add_zero]; rfl

include hc in
theorem patched_local (k : ℕ) (hX : Level X) :
    ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], ∀ p : A.S.rg.Point, A.S.rg.Adm (A.S.rg.input p) →
      FiniteKernel (A.S.rg.input p).w → ∀ φ ∈ periodicSet a,
      patchedOutput A g m k p a (project a X) φ = stateActivity A X φ (A.J.flow.f p) := by
  obtain ⟨r,hr⟩ := (window_eventually hX).exists
  filter_upwards [eventually_ge_atTop 29,eventually_ge_atTop (2*r+2),patch_matches hc k r]
    with a ha hl hm _ p hp hw φ hφ
  have hy := chart_contains a hr
  have h := (chart_lift hl).mono hy
  have he := chart_section hl hr
  change _ = evalData A (stateK A (A.J.flow.f p)) X φ
  by_cases hz : Conn Adj (project a X)
  · have hu := h.state_step (A := A) hp ha hφ hz (stateK_regular (A := A) hp hw)
      (K := patchedK A g m k p (a*P.L)) (fun Y hh => hm p Y (hh.trans hy))
    rw [he] at hu
    exact hu
  have hn := h.not_poly hz P.odd.pos
  rw [he] at hn
  rw [patch_supported hp ha g m k hc _ hz,stateK_step hp,evalData,relabelRemainder_supported _ _ hn]
  rfl

end
end ConformalPhi4.Volume
