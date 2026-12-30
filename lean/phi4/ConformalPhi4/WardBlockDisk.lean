import ConformalPhi4.WardBlockOffOrbit

/-! A complex disk for the chart variation at a fixed shell. -/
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
local instance (priority := high) diskSiteEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _
variable [NeZero P.L] {x : A.Tangent} {φ : Sm} {z : ℂ}
    (hc : A.Critical g m) (he : P.A*ε ≤ 1) (hx : ‖x‖ ≤ 1/10)
    (hz : ‖z‖ ≤ 2) (ha : 29 ≤ a) (hφ : φ ∈ periodicSet a)


def diskInput (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent) (z : ℂ) :=
  A.S.rg.line (A.path g m k) (A.S.rg.physical x) z

omit [NeZero P.L] in
lemma disk_kernel (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent) (z : ℂ) :
    (diskInput A g m k x z).w = (A.input g m k).w := by
  apply weighted_ext
  change (A.input g m k).w.data + z • (toWeighted (0 : realKernelSpace).val).data = _
  rw [toWeighted_data]
  change _ + z • (0 : kernelSpace).val = _
  rw [Submodule.coe_zero,smul_zero,add_zero]

omit [NeZero P.L] in
lemma disk_real (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent) (t : ℝ) :
    diskInput A g m k x t = A.S.rg.input (layerPath A g m k x t) :=
  RG.line_real ..

include hc hx hz in
omit [NeZero P.L] in
lemma disk_adm (k : ℕ) : A.S.rg.Adm (diskInput A g m k x z) := by
  apply A.S.rg.line_adm A.budget.box
  rw [RG.physical_norm]
  nlinarith only [hx,hz,norm_nonneg z,show A.S.rg.size (A.path g m k) ≤ 1/4 from hc.1 k]

include hc he hx hz in
omit [NeZero P.L] in
lemma disk_couplings (k : ℕ) :
    InCouplingRange P.A (D.center P.L ε) (1/6) ((A.input g m k).g+z*dotG A x)
      ((A.input g m k).m+z*dotM A x) := by
  have hu := (disk_adm hc hx hz k).couplings
  exact ⟨hu.1,hu.2.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge A.S.pos (A.S.range.2.trans he) (by norm_num)) P.Ap.le)⟩

def diskData (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent) (z : ℂ) :=
  stepInputK P.L 0 (A.J.D.C:E3 → ℝ) (diskInput A g m k x z)

omit [NeZero P.L] in
lemma disk_data_eq (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent) (φ : Sm)
    (z : ℂ) (Y : Finset Blk) :
    evalData A (diskData A g m k x z) Y φ = variedActivity A g m k φ x z Y := by
  rw [evalData,diskData,stepInputK,disk_kernel]
  rfl

include hc he hx hz in
omit [NeZero P.L] in
lemma disk_cost (k : ℕ) : large A 0 0 P.κ (diskData A g m k x z) ≤
    ENNReal.ofReal (lineCost P (D.center P.L ε)) := by
  let u := diskInput A g m k x z
  have hu := disk_adm hc hx hz k
  have hw : FiniteKernel u.w := by unfold u; rw [disk_kernel]; exact hc.finite _
  let Q := fun X (φ : BMS.Field A.S.rg.σ A.S.rg.hσ X) =>
    localQ P.L 0 u.g (A.J.D.C:E3 → ℝ) u.w φ *
      Complex.exp (-potential Set.univ u.g u.m ((A.J.D.C:E3 → ℝ) 0) φ)
  have hq (X) (hh : IsPoly P.L 0 X) : Regular (Q X) := by
    have ht := A.trace_bound hh.2
    exact (ht.localQ_regular 0 u.g hw (A.bounded_C X)).mul
      (ht.potential_regular MeasurableSet.univ _ _ _).neg.exp
  have hr : InCouplingRange P.A (D.center P.L ε) (1/6) u.g u.m := disk_couplings hc he hx hz k
  have hf := (A.local_est.qBound 0 u.g u.m u.w hr hu.kernels).1
  have := P.Cp; have := P.Ap; have := A.S.pos
  rw [lineCost,ENNReal.ofReal_add (by positivity) (by positivity)]
  unfold large globalFieldNorm
  let F := fun X (f : BMS.Field A.S.rg.σ A.S.rg.hσ X → ℂ) => fieldNorm A.S.rg.h P.κ f
  refine le_trans (b := polymerNorm P.L 0 0 ((fun X => F X (Q X)) + (fun X => F X (u.R X))))
    (polymerNorm_mono_poly fun X hy => ?_)
    ((polymerNorm_add_le _ _ _ _ _).trans (add_le_add hf hu.activity))
  obtain ⟨U,hU⟩ := hq X hy
  obtain ⟨V,hV⟩ := hu.regular X hy
  change fieldNorm _ _ (fun φ => Q X φ + u.R X φ) ≤ F X (Q X) + F X (u.R X)
  change V.toFun = u.R X at hV
  rw [← hU,← hV]
  exact fieldNorm_add_le _ _ U V

include hc hx hz in
omit [NeZero P.L] in
lemma disk_regular (k : ℕ) (Y : Finset Blk) :
    Regular (diskData A g m k x z Y) := by
  let u := diskInput A g m k x z
  have hu := disk_adm hc hx hz k
  have hw : FiniteKernel u.w := by unfold u; rw [disk_kernel]; exact hc.finite _
  by_cases hh : IsPoly P.L 0 Y
  · have ht := A.trace_bound hh.2
    have hq := ht.localQ_regular (L := P.L) 0 u.g hw (A.bounded_C Y)
    exact (hq.mul (ht.potential_regular MeasurableSet.univ _ _ _).neg.exp).add (hu.regular Y hh)
  have hn := stepInputK_supported (A.J.D.C:E3 → ℝ) (u := u) hu.support
  rw [show diskData A g m k x z Y = fun _ => 0 from funext (hn _ hh)]
  exact Regular.const _

include hc he hx hz in
omit [NeZero P.L] in
lemma disk_cell (k : ℕ) (φ : Sm) (i : Site a) :
    ‖torusCells A g m k x φ a z i‖ ≤ 2 := by
  let S : Finset Blk := {sectionCell i}
  have hl : ∀ j ∈ S, j.lev = 0 := by simp [S,sectionCell,block]
  have hs := (A.local_est.stability S 0 hl (blockRegion S) (region_meas _)
    (Set.Subset.refl _) _ _ (disk_couplings hc he hx hz k)).1
  rw [potential_full] at hs
  have h := Wick.star_stable hs (restrictSmooth A.S.rg.σ A.S.rg.hσ S φ)
  rw [card_singleton,pow_one] at h
  apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 2)).mp
  rw [ENNReal.ofReal_ofNat]
  exact (Frame.jet_value _ _ _).trans h

def diskPatch (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent) (z : ℂ) : Sequence :=
  fun a _ => torusK A g m k a + chartField a (a/3) A (diskData A g m k x z - A.bulkInput g m k)

lemma diskPatch_real (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent) (t : ℝ) :
    diskPatch A g m k x t = patchedK A g m k (layerPath A g m k x t) := by
  unfold diskPatch diskData
  rw [disk_real]; rfl

include ha hc he hx hz in
omit [NeZero P.L] in
lemma disk_chart (k : ℕ) :
    NormBound A P.κ (chartField a (a/3) A (diskData A g m k x z))
      (lineCost P (D.center P.L ε)) :=
  chartField_bound (A := A) (by omega) (disk_regular hc hx hz k)
    (stepInputK_supported _ (disk_adm hc hx hz k).support) _ (lineCost_nn A)
    (disk_cost hc he hx hz k)

end
end ConformalPhi4.Volume
