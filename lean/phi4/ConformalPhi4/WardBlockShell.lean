import ConformalPhi4.WardBlockDiskInt

/-! At fixed volume and fixed external field the derivative of the
next gas including the vacuum is the integral of all incoming marks. -/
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
local instance (priority := high) shellDerivativeEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _
variable [NeZero P.L] {x : A.Tangent} {φ : Sm} {z : ℂ}
    (hc : A.Critical g m) (he : P.A*ε ≤ 1) (hx : ‖x‖ ≤ 1/10)
    (hz : ‖z‖ ≤ 2) (ha : 29 ≤ a) (hφ : φ ∈ periodicSet a)

variable (room : MarkRoom A) (hε : P.A*ε ≤ P.cL)
set_option maxHeartbeats 450000

include hφ in
lemma diskGas_real (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent) (t : ℝ) :
    diskGas a A g m k x φ t =
      stateDensity A (layerPath A g m k x t) (patchedK A g m k (layerPath A g m k x t)) a φ := by
  rw [diskGas,diskPatch_real,stateDensity]
  refine congrArg (fun v => Z v _) ?_
  funext i
  let p := layerPath A g m k x t
  have h := bare_potential A.S.rg.hσ (NeZero.pos a) hφ (A.S.rg.gbar+p.1) p.2.1
    (D.P (scalingDimension ε) 0 1 0) (sectionCell i)
  rw [show reduce a (sectionCell i).pos = i from section_residue i,state_g A p,← wick_eq A] at h
  have hm : (p.2.1 : ℂ) = (A.S.rg.input p).m := rfl
  rw [hm,show A.S.rg.input p = diskInput A g m k x t from (disk_real A g m k x t).symm] at h
  rw [stateSite,← wick_eq A]
  exact h.symm

lemma diskPatch_zero (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent) :
    diskPatch A g m k x 0 a = torusK A g m k a := by
  rw [← Complex.ofReal_zero,diskPatch_real,layerPath_zero,patch_start]

include hc in
lemma diskPatch_deriv (k : ℕ) (x : A.Tangent) (φ : Sm) (Y : Finset (Site a)) :
    HasDerivAt (fun z => diskPatch A g m k x z a Y φ) (chartVelocity A g m k x a Y φ) 0 := by
  simp only [diskPatch,chartVelocity,Pi.add_apply,chartField]
  split
  · simp only [evalData,Pi.sub_apply]
    have hh : Level (Y.image (block 0 ∘ unchart a (a/3))) := by
      intro i hi; obtain ⟨_,_,rfl⟩ := mem_image.mp hi; rfl
    let Z := Y.image (block 0 ∘ unchart a (a/3))
    change HasDerivAt (fun z => torusK A g m k a Y φ + (evalData A (diskData A g m k x z) Z φ -
        evalData A (A.bulkInput g m k) Z φ)) _ _
    simp_rw [disk_data_eq]
    exact ((hc.varied_activity_deriv k φ x hh).sub_const _).const_add _
  exact hasDerivAt_const _ _

include hc hφ in
theorem diskGas_deriv (k : ℕ) (x : A.Tangent) :
    HasDerivAt (diskGas a A g m k x φ) (torusSum A g m k x (chartVelocity A g m k x) φ a) 0 := by
  let w := chartVelocity A g m k x
  let dv := fun i : Site a => cellDirection A g m k (sectionCell i) x φ
  let K := fun z => atField (diskPatch A g m k x z a) φ
  have hu (i : Site a) (_ : i ∈ univ) :
      HasDerivAt (fun t => torusCells A g m k x φ a t i) (dv i) 0 :=
    varied_cell_deriv A g m k φ x _
  have hv (Y : Finset (Site a)) (_ : Y ⊆ univ) (_ : Y.Nonempty) :
      HasDerivAt (fun t => K t Y) (atField (w a) φ Y) 0 := diskPatch_deriv hc k x φ Y
  have h := BulkGas.derivative adj_refl (fun _ _ => adj_symm) dv (atField (w a) φ)
    (torusCells A g m k x φ a) K hu hv
  unfold diskGas Z
  refine h.congr_deriv ?_
  have hz : FluctuationLaw.smearSource 0 = 0 := by ext; simp [FluctuationLaw.smearSource]
  have he : K 0 = atField (torusK A g m k a) φ := by unfold K; rw [diskPatch_zero]
  unfold torusSum
  refine sum_congr rfl fun i _ => ?_
  rw [torusCells_zero A g m k x φ hφ,he,
    density₁,hz,Pi.zero_apply,Complex.ofReal_zero,Complex.exp_zero,one_mul,torusDerivative_eval,
    section_residue,Marked,mark_frozen _ _ dv]

def patchDensity (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent)
    (a : ℕ) [NeZero a] (φ : Sm) (t : ℝ) :=
  let p := layerPath A g m k x t
  stateVac A a p * stateDensity A (A.J.flow.f p) (patchedOutput A g m k p) a φ

include hc hx ha hφ room hε in
theorem shell_derivative (k : ℕ) :
    let H := fun ζ => torusSum A g m k x (chartVelocity A g m k x)
      (down P.L ε φ + ζ) (a*P.L)
    Integrable H (lawAt A a) ∧ HasDerivAt (patchDensity A g m k x a φ)
      (∫ ζ, H ζ ∂lawAt A a) 0 := by
  intro H
  let G := fun ζ => diskGas (a*P.L) A g m k x (down P.L ε φ + ζ)
  have he : (fun ζ => deriv (G ζ) 0) =ᵐ[lawAt A a] H := by
    filter_upwards [(lawAt_spec A a).2.2.2.2] with ζ hζ
    rw [side_shell (by omega : 3 ≤ a),← Nat.cast_mul] at hζ
    exact (diskGas_deriv hc (down_add_periodic hφ hζ ε) k x).deriv
  obtain ⟨hi,hd⟩ := integral_disk_derivative hc hx ha hφ room.toRoom k
  refine ⟨hi.congr he,?_⟩
  rw [← integral_congr_ae he]
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [layerPath_adm hc k x] with t ht
  dsimp only [patchDensity]
  rw [← patch_step (A := A) ht.1 ha hφ ht.2 room hε hc k]
  unfold integrate blend
  rw [pow_one]
  refine integral_congr_ae ?_
  filter_upwards [(lawAt_spec A a).2.2.2.2] with ζ hζ
  rw [side_shell (by omega : 3 ≤ a),← Nat.cast_mul] at hζ
  exact (diskGas_real (down_add_periodic hφ hζ ε) A g m k x t).symm

end
end ConformalPhi4.Volume
