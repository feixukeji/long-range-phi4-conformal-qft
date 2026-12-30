import ConformalPhi4.WardBlockChart

/-! Differentiate the entire gas on the torus. The derivative of the
activity may include terms on winding supports. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins Cluster
open Dynamics FSp JetN
set_option maxHeartbeats 150000
set_option maxRecDepth 1000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g m C B}
  {a : ℕ} [NeZero a] {n : ℕ} {y : Blk} {X : Finset Blk}
local instance (priority := high) gasSiteEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _

variable [NeZero P.L] (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent)
    (w : Sequence) (φ : Sm)

def sectionCell (i : Site a) := block 0 (rep i)

lemma section_residue (i : Site a) : residue a (sectionCell i) = i := reduce_rep i

def torusCells (a : ℕ) [NeZero a] (t : ℂ) (i : Site a) :=
  variedCell A g m k φ x t (sectionCell i)

def torusActivities (a : ℕ) [NeZero a] (t : ℂ) :=
  atField (torusK A g m k a) φ + t • atField (w a) φ

def variedTorus (a : ℕ) [NeZero a] (t : ℂ) :=
  Z (torusCells A g m k x φ a t) (torusActivities A g m k w φ a t)

omit [NeZero P.L] in
lemma torusCells_zero (hp : φ ∈ periodicSet a) :
    torusCells A g m k x φ a 0 = siteWeight a A g m k φ := by
  funext i
  have h := lift_site A g m k hp (sectionCell i)
  rw [section_residue] at h
  rw [torusCells,variedCell_zero]; exact h

lemma variedTorus_zero (hp : φ ∈ periodicSet a) :
    variedTorus A g m k x w φ a 0 = density₀ a A g m k φ := by
  rw [variedTorus,torusCells_zero A g m k x φ hp,torusActivities,zero_smul,add_zero]
  rfl

def torusSum (a : ℕ) [NeZero a] :=
  ∑ i : Site a, density₁ a A g m k 0 (torusDerivative A g m k (sectionCell i) x w a) φ

lemma mark_frozen {ι : Type} (T : ι → ι → Prop) (S : Finset ι) (dv : ι → ℂ)
    (K dK : Finset ι → ℂ) (i : ι) :
    BulkGas.mark T S dv K dK i = BulkGas.mark T S (fun _ => dv i) K dK i := rfl

theorem torus_deriv (hp : φ ∈ periodicSet a) :
    HasDerivAt (variedTorus A g m k x w φ a) (torusSum A g m k x w φ a) 0 := by
  let dv := fun i : Site a => cellDirection A g m k (sectionCell i) x φ
  have hu (i : Site a) (_ : i ∈ univ) :
      HasDerivAt (fun t => torusCells A g m k x φ a t i) (dv i) 0 :=
    varied_cell_deriv A g m k φ x _
  have hv (Y : Finset (Site a)) (_ : Y ⊆ univ) (_ : Y.Nonempty) :
      HasDerivAt (fun t => torusActivities A g m k w φ a t Y) (atField (w a) φ Y) 0 := by
    simpa only [torusActivities,Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul] using!
      (((hasDerivAt_id' (0:ℂ)).mul_const (atField (w a) φ Y)).const_add
        (atField (torusK A g m k a) φ Y))
  have h := BulkGas.derivative adj_refl (fun _ _ => adj_symm) dv (atField (w a) φ)
    (torusCells A g m k x φ a) (torusActivities A g m k w φ a) hu hv
  unfold variedTorus Z
  refine h.congr_deriv ?_
  have hz : FluctuationLaw.smearSource 0 = 0 := by ext; simp [FluctuationLaw.smearSource]
  unfold torusSum
  refine sum_congr rfl fun i _ => ?_
  rw [torusCells_zero A g m k x φ hp,torusActivities,zero_smul,add_zero,
    density₁,hz,Pi.zero_apply,Complex.ofReal_zero,Complex.exp_zero,one_mul,torusDerivative_eval,
    section_residue,Marked,mark_frozen _ _ dv]

/-- Restrict the coefficient derivative to a fixed collection of ordinary
blocks before summing. -/
def partialTorus (S : Finset Blk) (a : ℕ) [NeZero a] :=
  ∑ y ∈ S, density₁ a A g m k 0 (torusDerivative A g m k y x w a) φ

theorem partial_full :
    partialTorus A g m k x w φ (univ.image (sectionCell (a := a))) a =
      torusSum A g m k x w φ a := by
  have hi : Function.Injective (sectionCell (a := a)) := Function.LeftInverse.injective section_residue
  exact sum_image hi.injOn

end
end ConformalPhi4.Volume
