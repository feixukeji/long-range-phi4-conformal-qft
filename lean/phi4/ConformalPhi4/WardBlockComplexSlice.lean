import ConformalPhi4.WardBlockLocalVelocity
import ConformalPhi4.WardBlockContourSum

/-! Complex extensions of the periodic shell factors, evaluated on any
lift of each site. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins Cluster
open Dynamics FSp JetN
set_option maxHeartbeats 600000
set_option maxRecDepth 2800
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g m C B}
  {a : ℕ} [NeZero a] {n : ℕ} {y : Blk} {X : Finset Blk}
local instance (priority := high) discSiteEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _
variable [NeZero P.L] {x : A.Tangent} {φ : Sm} {z : ℂ}
    (hc : A.Critical g m) (hx : ‖x‖ ≤ 1/10)
    (hz : ‖z‖ ≤ 2) (ha : 29 ≤ a) (hφ : φ ∈ periodicSet a)
    (room : MarkRoom A) (k : ℕ)

lemma complex_ext {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ t : ℝ, f t = g t) : f = g := by
  have h₀ : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ))
    filter_upwards [self_mem_nhdsWithin] with t ht using Complex.ofReal_ne_zero.mpr ht
  apply (hf.differentiableOn.analyticOnNhd isOpen_univ).eq_of_frequently_eq
    (hg.differentiableOn.analyticOnNhd isOpen_univ) (z₀ := 0)
  exact h₀.frequently (Eventually.of_forall h).frequently

def discSlice (a : ℕ) [NeZero a] (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent)
    (z : ℂ) (φ : Sm) : Slice a P.L :=
  let u := diskInput A g m k x z
  ⟨fun i => diskBase A g m k x (down P.L ε φ) i z,
    fun i ζ => diskP A g m k x φ i ζ z,
    pinnedExtract (stepF₀ P.L ε A.J.D.cov A.J.M.P u),
    pinnedExtract (fun W l => stepF₁ P.L ε A.J.D.cov A.J.M.P u W l
      (restrictSmooth A.S.rg.σ A.S.rg.hσ {l} φ))⟩

include hφ in
omit [NeZero P.L] in
lemma complex_cell (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent)
    (z : ℂ) (l : Blk) :
    let u := diskInput A g m k x z
    torusCells A g m k x φ a z (residue a l) =
      cellFactor u.g u.m (A.J.D.cov.C 0) (restrictSmooth A.S.rg.σ A.S.rg.hσ {l} φ) := by
  let T := fun z => diskInput A g m k x z
  let R := restrictSmooth A.S.rg.σ A.S.rg.hσ {l}
  have ht (l : Blk) := A.trace_bound (X := {l}) (i := l.lev) (by simp)
  have h := complex_ext (f := fun z => torusCells A g m k x φ a z (residue a l))
    (g := fun z => cellFactor (T z).g (T z).m (A.J.D.cov.C 0) (R φ))
    ((cell_change (ht _) _ _ (dotG A x) (dotM A x) _).entire.value _)
    ((cell_change (ht _) _ _ (dotG A x) (dotM A x) _).entire.value _) (by
      intro t
      let p := layerPath A g m k x t
      have e := bare_potential A.S.rg.hσ (NeZero.pos a) hφ (A.S.rg.gbar+p.1) p.2.1
        (D.P (scalingDimension ε) 0 1 0) l
      rw [state_g A p,← wick_eq A] at e
      rw [diskCell_real hφ, stateSite,← wick_eq A]
      dsimp only [T]
      rw [disk_real]; exact e)
  exact congrFun h z

include hφ in
lemma complex_base (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent)
    (z : ℂ) (l : Blk) :
    let u := diskInput A g m k x z
    (discSlice a A g m k x z φ).v (residue (a*P.L) l) =
      cellFactor u.g u.m (ctAt P.L ε A.J.D.cov)
        (restrictSmooth A.S.rg.σ A.S.rg.hσ {l} (down P.L ε φ)) := by
  let R := restrictSmooth A.S.rg.σ A.S.rg.hσ {l}
  have ht := A.trace_bound (X := {l}) (i := l.lev) (by simp)
  let u := diskInput A g m k x
  have h := complex_ext (diskBase_entire A g m k x (down P.L ε φ) (residue (a*P.L) l))
    (g := fun z => cellFactor (u z).g (u z).m (ctAt P.L ε A.J.D.cov) (R (down P.L ε φ)))
    ((cell_change ht _ _ (dotG A x) (dotM A x) _).entire.value _) (by
      intro t
      dsimp only [u]
      rw [diskBase_real hφ,disk_real]
      exact state_block hφ A (layerPath A g m k x t) l)
  exact congrFun h z

include hφ in
lemma complex_p (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent)
    (z : ℂ) (i : Site (a*P.L)) {ζ : Sm} (hζ : ζ ∈ periodicSet (↑(a*P.L):ℝ)) :
    let u := diskInput A g m k x z
    let R := restrictSmooth A.S.rg.σ A.S.rg.hσ {lower P.L rep i}
    (discSlice a A g m k x z φ).p i ζ =
      localP u.g u.m (A.J.D.cov.C 0) (ctAt P.L ε A.J.D.cov) (R ζ) (R (down P.L ε φ)) := by
  have h₁ := complex_cell (down_add_periodic hφ hζ ε) A g m k x z (lower P.L rep i)
  have h₂ := complex_base hφ A g m k x z (lower P.L rep i)
  rw [residue_lower reduce_rep] at h₁ h₂
  dsimp only [localP]
  rw [← map_add,add_comm ζ]
  exact congrArg₂ (· - ·) h₁ h₂

end
end ConformalPhi4.Volume
