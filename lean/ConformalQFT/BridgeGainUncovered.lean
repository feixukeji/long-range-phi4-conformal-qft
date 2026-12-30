import ConformalQFT.BridgeGainWeights
import ConformalQFT.BridgeGainScale
import ConformalPhi4.Volume.PartialFibre

/-! Under the change of variables, the remaining fine potentials
integrate over the coarse region with exactly the occupied cells deleted.
This uses the canonical child representatives, even for winding sets. -/
namespace ConformalQFT.Lattice.Bridge.Gain
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical JetN
open Volume (along rep reduce_rep children lower upper down Direction h_pos)
open Mesh.Quotient.Gain (blocks below patch all_children)
open DCutoff (periodicSet)
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
set_option Elab.async false
attribute [local instance high] Bridge.siteEq

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  (A : D.Dynamics P ε) (J : A.S.rg.Shell) (y : A.S.rg.Point) {a : ℕ} [NeZero a] [NeZero P.L]
  {X : Finset (Volume.Site a)} {Y : Finset (Volume.Site (a*P.L))}

def freePart (X : Finset (Volume.Site a)) (Y : Finset (Volume.Site (a*P.L))) (φ : Sm) :=
  ∏ i ∈ children P.L X \ Y, (portion A J y a φ).v i

def remaining {L : ℕ} [NeZero L] (X : Finset (Volume.Site a)) (Y : Finset (Volume.Site (a*L))) :=
  blockRegion (blocks X) \ scaledRegion L (below L Y)

def damp (X : Finset (Volume.Site a)) (Y : Finset (Volume.Site (a*P.L))) (φ : Sm) :=
  Real.exp (-(A.S.rg.gbar/4)*quarticOn (remaining X Y) (patch X φ))

omit [NeZero a] in
lemma damp_le (φ : Sm) : damp A X Y φ ≤ 1 := decay_le A _ _

def coarseV (X : Finset (Volume.Site a)) (Y : Finset (Volume.Site (a*P.L))) :=
  BMS.potential (X := blocks X) (hσ := A.S.rg.hσ) (remaining X Y)
    (((P.L:ℝ)^ε : ℝ)*(A.S.rg.input y).g)
    (((P.L:ℝ)^((3+ε)/2) : ℝ)*(A.S.rg.input y).m) (J.D.cov.Cp 0)

lemma free_eq (hy : Y ⊆ children P.L X) {φ : Sm} (hp : φ ∈ periodicSet a) :
    freePart A J y X Y φ = Complex.exp (-coarseV A J y X Y (patch X φ)) := by
  have hz : ∀ z ∈ blocks X, z.lev = 0+1 := Volume.upper_level _ _
  have hu : below P.L Y ⊆ kids P.L (blocks X) := by
    rw [← all_children P.odd]
    exact image_mono _ hy
  have hq := Volume.partial_potential P.odd A.S.rg.hσ hz
    (Y := kids P.L (blocks X) \ below P.L Y) sdiff_subset
    φ ε J.D.cov (A.S.rg.gbar + y.1) y.2.1
  rw [scaled_erase P.odd hz hu,input_g A y,input_m A y] at hq
  have hinj : Function.Injective (lower P.L (rep (a := a))) := Volume.lower_inj reduce_rep
  rw [← all_children P.odd,below,below,← image_sdiff _ _ hinj] at hq
  refine Eq.trans ?_ (congrArg (fun z => Complex.exp (-z)) hq)
  rw [← sum_neg_distrib,Complex.exp_sum,prod_image hinj.injOn]
  refine prod_congr rfl fun i _ => ?_
  have hh := block_weight A J y hp (lower P.L rep i)
  rw [Volume.Slice.blockV,Volume.residue_lower reduce_rep] at hh
  exact hh

lemma free_jet (h : A.S.rg.size y ≤ 1) (he : P.A * ε ≤ 1) (hy : Y ⊆ children P.L X)
    {φ f : Sm} (hp : φ ∈ periodicSet a) (hf : Direction A.S.rg.h X f) :
    let U := along (freePart A J y X Y) φ f
    ContDiff ℝ 9 U ∧ Jn 9 U 0 ≤ 2^X.card * damp A X Y φ := by
  have hz : ∀ z ∈ blocks X, z.lev = 1 := Volume.upper_level _ _
  have hm : MeasurableSet (remaining X Y) :=
    (region_meas _).diff (scaled_meas P.odd.pos _)
  have hv : StablePotential A.S.rg.h A.S.rg.t (D.center P.L ε) (remaining X Y)
      (coarseV A J y X Y) :=
    ((shell_est A J).stability _ _ hz _ hm Set.sdiff_subset _ _ (End.couplings A y h he)).2.2
  have hd : ContDiff ℝ 9 (coarseV A J y X Y) :=
    (A.trace_bound hz).potential_smooth hm _ _ _
  have hf' : directionNorm 6 A.S.rg.hσ (blocks X) (patch X f) ≤ A.S.rg.h := by
    refine directionNorm_restrict_le _ (h_pos A).le fun z hz => ?_
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact hf.2 (rep i) (by rwa [reduce_rep])
  have hU : along (freePart A J y X Y) φ f = fun t =>
      Complex.exp (-coarseV A J y X Y (patch X φ + t • patch X f)) := by
    funext t
    rw [along,free_eq A J y hy (hf.line hp t),map_add,map_smul]
    rfl
  have hj := stable_line A hv hd (patch X φ) (patch X f) hf'
  have hc : (blocks X).card = X.card := card_image_of_injective _ (Volume.upper_inj reduce_rep)
  rw [hc] at hj
  rw [hU]
  exact hj

end
end ConformalQFT.Lattice.Bridge.Gain
