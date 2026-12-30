import ConformalPhi4.WardBlockIterate

/-! One shell off the critical orbit. On a lift, the full periodic
output agrees with the nonlinear RG map for every admissible input. -/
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


def stateK (A : D.Dynamics P ε) (p : A.S.rg.Point) :=
  stepInputK P.L 0 (A.J.D.C:E3 → ℝ) (A.S.rg.input p)

def counterZero (A : D.Dynamics P ε) (p : A.S.rg.Point) :=
  stepF₀ P.L ε A.J.D.cov A.J.M.P (A.S.rg.input p)

def counterField (A : D.Dynamics P ε) (p : A.S.rg.Point) (φ : Sm) (W : Finset Blk) (i : Blk) :=
  stepF₁ P.L ε A.J.D.cov A.J.M.P (A.S.rg.input p) W i
    (restrictSmooth A.S.rg.σ A.S.rg.hσ {i} φ)

def stateSlice (a : ℕ) (A : D.Dynamics P ε) (p : A.S.rg.Point) (φ : Sm) :=
  Slice.initial a P.L D (scalingDimension ε) (A.S.rg.gbar + p.1) p.2.1
    (down P.L ε φ) (pinnedExtract (counterZero A p)) (pinnedExtract (counterField A p φ))

lemma stateSlice_actual (a : ℕ) (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (φ : Sm) :
    stateSlice a A (A.path g m k) φ = actual a A g m k φ := rfl

lemma state_g (A : D.Dynamics P ε) (p : A.S.rg.Point) :
    ((A.S.rg.gbar + p.1:ℝ):ℂ) = (A.S.rg.input p).g := Complex.ofReal_add _ _

include hp ha in
lemma state_zero {i : Blk} {W : Finset Blk} (φ : Sm) (hl : i.lev = 1) (hw : W ∈ sm P.L i) :
    (stateSlice a A p φ).F₀ (project a W) (residue a i) = counterZero A p W i :=
  pinnedExtract_eq ha P.odd.pos hl hw (fun t _ => translate_F₀ (M := A.J.M) P.odd hp t W i)

include hp ha hφ in
lemma state_field {i : Blk} {W : Finset Blk} (hl : i.lev = 1) (hw : W ∈ sm P.L i) :
    (stateSlice a A p φ).F₁ (project a W) (residue a i) = counterField A p φ W i := by
  refine pinnedExtract_eq (F := counterField A p φ) ha P.odd.pos hl hw ?_
  intro t ht
  have h := translate_F₁ (M := A.J.M) P.odd hp t W i φ
  rw [offset_periodic hφ ht] at h
  exact h

include hφ in
lemma state_block (A : D.Dynamics P ε) (p : A.S.rg.Point) (x : Blk) :
    (stateSlice a A p φ).blockV x =
      Complex.exp (-potential Set.univ (A.S.rg.input p).g (A.S.rg.input p).m (ctAt P.L ε A.J.D.cov)
        (restrictSmooth A.S.rg.σ A.S.rg.hσ {x} (down P.L ε φ))) := by
  have hψ : down P.L ε φ ∈ periodicSet (↑(a*P.L):ℝ) := by
    rw [Nat.cast_mul]; exact down_periodic P.odd.pos hφ _
  rw [← state_g A p,ctAt,wick_next A]
  exact bare_potential _ (Nat.mul_pos (NeZero.pos a) P.odd.pos) hψ _ _ _ x

def stateP (A : D.Dynamics P ε) (p : A.S.rg.Point) (φ : Sm) :=
  let c := D.P (scalingDimension ε) 0 1 0
  ordinaryP A.S.rg.hσ (A.S.rg.gbar + p.1) p.2.1 c
    ((P.L:ℝ)^(-(2*scalingDimension ε))*c) (down P.L ε φ)

def stepActivity (A : D.Dynamics P ε) (p : A.S.rg.Point) :=
  concreteK P.L P.odd (scalingDimension ε) A.J.D.cov A.J.M.P id (A.S.rg.input p)

include hp in
lemma stateK_step :
    stateK A (A.J.flow.f p) = relabelRemainder P.L 0 1 (stepActivity A p) := by
  rw [stateK,A.J.flow_eq hp]
  erw [relabel_input P.odd.pos (A.J.D.C:E3 → ℝ) (A.J.out p),← A.next]
  apply congrArg (relabelRemainder P.L 0 1)
  funext Y ψ
  exact step_add_back P.L P.odd (scalingDimension ε) A.J.D.cov A.J.M.P A.J.v (A.S.rg.input p) Y ψ

def shellData (A : D.Dynamics P ε) (p : A.S.rg.Point) (φ : Sm) (Y : Finset Blk) (ζ : Sm) :=
  evalData A (stateK A p) Y (down P.L ε φ + ζ)

include hp ha hφ in
theorem local_slice {Z : Finset Blk} (hz : IsPoly P.L 1 Z) :
    let s := stateSlice a A p φ
    BMS.finiteStep P.L A.J.M.P (nb Z) s.blockV (shellData A p φ)
      (stateP A p φ) s.blockF s.blockE Z = evalData A (stepActivity A p) Z φ := by
  intro s
  have hd : 3-4*scalingDimension ε = ε := by unfold scalingDimension; ring
  have hc : -(3-ε)/2 = -(2*scalingDimension ε) := by unfold scalingDimension; ring
  let u := A.S.rg.input p
  have hcoef : stepRCoef P.L ε A.J.D.cov A.J.M.P u =
      fun Y => extractR A.J.M.P (fun ζ => restrictSmooth A.S.rg.σ A.S.rg.hσ Y ζ)
        (u.R Y) u.g u.m ((P.L:ℝ)^(-(2*scalingDimension ε)) * A.J.D.cov.Cp 0) := by
    funext Y; rw [stepRCoef,hc]
  unfold evalData stepActivity concreteK
  simp only [if_pos hz,hd,id_eq]
  refine finiteStep_congr P.odd hz.2 ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [dif_pos hx,shrinkField_restrictSmooth]
    exact state_block hφ A p x
  · intro Y hy
    funext ζ
    rw [dif_pos hy,shrinkField_restrictSmooth]
    simp only [shellData,evalData,map_add,down,add_comm (restrictSmooth _ _ _ ζ),stateK]
  · intro x hx
    funext ζ
    rw [dif_pos hx,shrinkField_restrictSmooth]
    unfold stateP ordinaryP
    have he : (A.J.D.C:E3 → ℝ) 0 = D.P (scalingDimension ε) 0 1 0 := wick_eq _
    rw [state_g A p,A.next,he]; rfl
  · intro i hi W hw
    have h₁ := state_zero (A := A) hp ha φ (hz.2 i hi) hw
    have h₂ := state_field (A := A) hp ha hφ (hz.2 i hi) hw
    rw [dif_pos hi,restrictField_restrictSmooth]
    have h₃ : s.blockF W i = counterZero A p W i + counterField A p φ W i :=
      congrArg₂ (· + ·) h₁ h₂
    erw [h₃,counterZero,counterField,stepF₀,stepF₁,hcoef]
  intro i hi
  have h₁ : s.blockE i = ∑ W ∈ sm P.L i, counterZero A p W i :=
    sum_congr rfl fun W hw => state_zero (A := A) hp ha φ (hz.2 i hi) hw
  rw [h₁]
  exact sum_congr rfl fun W _ => by erw [counterZero,stepF₀,hcoef]

variable [NeZero P.L] {Y : Finset (Site a)} {f : Site a → Grid}
local instance (priority := high) sliceVelocityEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _

include hp ha hφ in
theorem Lift.state_step (hx : Lift Y f) (hc : Conn Adj Y)
    (hr : ∀ Z, Regular (stateK A p Z)) {K : Activities (a*P.L)}
    (hm : Matches A K (stateK A p) Y f) :
    (stateSlice a A p φ).output (lawAt A a) (inNoise (L := P.L) ε φ K) Y =
      evalData A (stateK A (A.J.flow.f p)) (Y.image (block 0 ∘ f)) φ := by
  rw [stateK_step hp,hx.relabel hc]
  refine (hx.blockFormula A ha (lawAt_spec A a) (shellData A p φ) (stateP A p φ) ?_ ?_).trans
    (local_slice (A := A) hp ha hφ (hx.polymer hc P.odd.pos 1))
  · exact hm.copy hr hφ
  intro j hj
  exact copy_p (by omega) P.odd hx (down_periodic P.odd.pos hφ ε)
    A.S.rg.hσ (A.S.rg.gbar + p.1) p.2.1 _ _ j hj

end
end ConformalPhi4.Volume
