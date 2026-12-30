import ConformalQFT.MeshExtraction
import ConformalQFT.MeshControl
import ConformalQFT.MeshIndependent
import ConformalQFT.MeshAverage
import ConformalQFT.MeshQBound
import ConformalQFT.MeshPBound
import ConformalQFT.MeshTaylor

/-! The mesh transformation with the auxiliary complex parameter.
The averaged remainder uses the continuous Sobolev field. Every local
subtraction, including the mixed derivative, is sampled at sites. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 1200000

structure Input (σ : ℕ) (hσ : 2 ≤ σ) where
  g : ℂ
  m : ℂ
  w : Kernels
  R : ∀ X : Finset Blk, BMS.Field σ hσ X → ℂ

variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk} {x : Blk}

def bare (σ : ℕ) (hσ : 2 ≤ σ) (g m : ℂ) : Input σ hσ := ⟨g,m,0,fun _ _ => 0⟩

def Input.withoutR (u : Input σ hσ) : Input σ hσ := {u with R := fun _ _ => 0}

def Input.activity (u : Input σ hσ) (H L i : ℕ) (C : Site → ℝ)
    (X : Finset Blk) (φ : BMS.Field σ hσ X) :=
  Q.weighted H L i u.g u.m C u.w φ + u.R X φ

@[simp] lemma bare_activity (H L i : ℕ) (C : Site → ℝ) (g m : ℂ) (φ : BMS.Field σ hσ X) :
    (bare σ hσ g m).activity H L i C X φ = 0 := by
  simp [Input.activity,bare,Q.weighted]

def probes (u : Input σ hσ) (P : Measure Sm) (ct : ℝ) : Coefficients :=
  fun X => extractR P (restrictSmooth σ hσ X) (u.R X) u.g u.m ct

def single (H : ℕ) (g m : ℂ) (c ct : ℝ) (z : ℂ) (ζ φ : BMS.Field σ hσ {x}) :=
  let p := meshPotential H ∅ g 0 c (ζ+φ) - meshPotential H ∅ g 0 ct φ
  let q := meshPotential H ∅ 0 m c (ζ+φ) - meshPotential H ∅ 0 m ct φ
  let e := Complex.exp (-meshPotential H ∅ g m ct φ)
  let a := e * (-p)
  let b := e * (p^2/2-q)
  z*a + z^2*b + z^3*(localDifference H g m c ct ζ φ - a - b)

@[simp] lemma single_one (H : ℕ) (g m : ℂ) (c ct : ℝ) (ζ φ : BMS.Field σ hσ {x}) :
    single H g m c ct 1 ζ φ = localDifference H g m c ct ζ φ := by
  unfold single; ring

def doubleActivity (H L : ℕ) (C : Site → ℝ) (ct : ℝ) (u : Input σ hσ) (z : ℂ)
    (X : Finset Blk) (ζ φ : BMS.Field σ hσ X) :=
  let b := meshQ H L 0 u.g C u.w (ζ+φ) * Complex.exp (-meshPotential H ∅ u.g u.m ct φ)
  z^2*b + z^3*(u.activity H L 0 C X (ζ+φ)-b)

@[simp] lemma double_one (H L : ℕ) (C : Site → ℝ) (ct : ℝ) (u : Input σ hσ)
    (ζ φ : BMS.Field σ hσ X) :
    doubleActivity H L C ct u 1 X ζ φ = u.activity H L 0 C X (ζ+φ) := by
  unfold doubleActivity; ring

namespace Step

def pull (ho : Odd L) (d : ℝ) (φ : BMS.Field σ hσ Z) (hx : up (L := L) x ∈ Z) :=
  shrinkField ho d (X := {x}) (fun _ hy => (Finset.mem_singleton.mp hy).symm ▸ hx) φ

def omitted (H : ℕ) (ho : Odd L) (d : ℝ) (g m : ℂ) (ct : ℝ)
    (φ : BMS.Field σ hσ Z) (x : Blk) :=
  if hx : up (L := L) x ∈ Z then
    Complex.exp (-meshPotential H ∅ g m ct (pull ho d φ hx))
  else 1

def factorK (H : ℕ) (ho : Odd L) (d : ℝ) (C : Site → ℝ) (ct : ℝ) (u : Input σ hσ)
    (φ : BMS.Field σ hσ Z) (z : ℂ) (X : Finset Blk) (ζ : Sm) :=
  if hu : ∀ x ∈ X, up (L := L) x ∈ Z then
    doubleActivity H L C ct u z X (restrictSmooth σ hσ X ζ) (shrinkField ho d hu φ)
  else 0

def factorP (H : ℕ) (ho : Odd L) (d : ℝ) (g m : ℂ) (c ct : ℝ)
    (φ : BMS.Field σ hσ Z) (z : ℂ) (x : Blk) (ζ : Sm) :=
  if hx : up (L := L) x ∈ Z then
    single H g m c ct z (restrictSmooth σ hσ {x} ζ) (pull ho d φ hx)
  else 0

def counter (H L : ℕ) (d c : ℝ) (v : ℕ → Site → ℝ) (gL : ℂ) (a : Coefficients)
    (φ : BMS.Field σ hσ Z) (z : ℂ) (W : Finset Blk) (l : Blk) :=
  if hl : l ∈ Z then
    let ψ := restrictField (Finset.singleton_subset_iff.mpr hl) φ
    z^2 * meshExtractQ (H*L) v gL c W ψ + z^3 * meshExtractR H L d W a ψ
  else 0

def vacuum (H L : ℕ) (d c : ℝ) (v : ℕ → Site → ℝ) (gL : ℂ) (a : Coefficients)
    (z : ℂ) (l : Blk) :=
  ∑ W ∈ sm L l, (z^2 * qVacuum (H*L) v gL W l +
    z^3 * rVacuum L ((L:ℝ)^(-(2*d))*c) W l a)

lemma counter_one (H L : ℕ) (d c : ℝ) (v : ℕ → Site → ℝ) (gL : ℂ) (a : Coefficients)
    (φ : BMS.Field σ hσ Z) :
    counter H L d c v gL a φ 1 = fun W l => if hl : l ∈ Z then
      meshExtract H L d c v gL a W (restrictField (Finset.singleton_subset_iff.mpr hl) φ)
    else 0 := by
  funext W l
  simp [counter,meshExtract]

lemma vacuum_one (H L : ℕ) (d c : ℝ) (v : ℕ → Site → ℝ) (gL : ℂ) (a : Coefficients) :
    vacuum H L d c v gL a 1 = fun l => ∑ W ∈ sm L l, meshVacuum H L d c v gL a W l := by
  funext l
  simp [vacuum,meshVacuum]

def path (F : ℝ → ℝ) (s : ℝ) (ho : Odd L) (k : ℕ) (P : Measure Sm) (u : Input σ hσ)
    (z : ℂ) (Z : Finset Blk) (φ : BMS.Field σ hσ Z) :=
  let d := (3-2*s)/2
  let C := Shell.covariance F s d L k
  let c := Shell.covariance F s d L (k+1) 0
  let ct := (L:ℝ)^(-(2*d))*c
  let a := probes u P ct
  let v := added F s L k
  let gL := scalePower L d 4 * u.g
  if IsPoly L 1 Z then
    finiteStep L P (nb Z) (omitted (L^k) ho d u.g u.m ct φ)
      (factorK (L^k) ho d C ct u φ z) (factorP (L^k) ho d u.g u.m (C 0) ct φ z)
      (counter (L^k) L d c v gL a φ z) (vacuum (L^k) L d c v gL a z) Z
  else 0

def second (F : ℝ → ℝ) (s : ℝ) (L k : ℕ) (u : Input σ hσ)
    (Z : Finset Blk) (φ : BMS.Field σ hσ Z) :=
  let d := (3-2*s)/2
  let w := nextKernel F s L k + transferKernel L d u.w
  Q.weighted (L^k*L) L 1 (scalePower L d 4 * u.g) (scalePower L d 2 * u.m)
    (Shell.covariance F s d L (k+1)) w φ

end Step

def meshStep (F : ℝ → ℝ) (s : ℝ) (ho : Odd L) (k : ℕ) (P : Measure Sm)
    (u : Input σ hσ) : Input σ hσ :=
  let d := (3-2*s)/2
  let C := Shell.covariance F s d L (k+1)
  let a := probes u P ((L:ℝ)^(-(2*d))*C 0)
  let gm := meshCouplings F s L k u.g u.m a
  let w := nextKernel F s L k + transferKernel L d u.w
  { g := gm.1
    m := gm.2
    w := w
    R := fun Z φ => Step.path F s ho k P u 1 Z φ - Q.weighted (L^k*L) L 1 gm.1 gm.2 C w φ }

lemma meshStep_supported (F : ℝ → ℝ) (s : ℝ) (ho : Odd L) (k : ℕ)
    (P : Measure Sm) (u : Input σ hσ) :
    SupportedOnPolymers L 1 (meshStep F s ho k P u).R := by
  intro Z hz φ
  simp [meshStep,Step.path,hz,Q.weighted,meshQ]

theorem meshStep_activity (F : ℝ → ℝ) (s : ℝ) (ho : Odd L) (k : ℕ)
    (P : Measure Sm) (u : Input σ hσ) :
    (meshStep F s ho k P u).activity (L^(k+1)) L 1 (Shell.covariance F s ((3-2*s)/2) L (k+1)) =
      Step.path F s ho k P u 1 := by
  funext Z φ
  rw [pow_succ]
  simp only [Input.activity,meshStep,add_sub_cancel]

theorem meshStep_kernel {F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)} {s : ℝ}
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1) (he : s ∈ Ioc (3/4:ℝ) (4/5))
    (ho : Odd L) (k : ℕ) (P : Measure Sm) {u : Input σ hσ}
    (hu : u.w = orbitKernel F s L k) :
    (meshStep F s ho k P u).w = orbitKernel F s L (k+1) := by
  obtain ⟨_,_,h⟩ := uniform_control hB hF hn
  simp only [meshStep,hu]
  exact (h s he L ho.pos k).2.2.2.symm

end
end ConformalQFT.Lattice.Mesh
