import ConformalQFT.BridgeResponseSum
import ConformalQFT.BridgeResponseExtract
import ConformalQFT.BridgeResponseVacuum

/-! Combine the two tails with the change from vacuum division.
All bounds use the original radius of the reference dynamics. -/
namespace ConformalQFT.Lattice.Bridge.Response
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (Activities Pol Slice Adj At JetBd diskRate diskRadius)
open Mesh.Quotient.Marks (totalCost rawCost object_nonneg spanAt options changed)
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6400
attribute [local instance high] siteEq
attribute [local irreducible] Dg Volume.fibreLoss

variable {a : ℕ} [NeZero a] {δ t p : ℝ} {w : Pol a ℝ}

lemma adjust {T U B : Sm → ℂ} {h κ : ℝ} {z : ℂ} {X : Finset (Volume.Site a)}
    (hδ : δ ∈ Set.Ioc (0:ℝ) 1) (ht : 0 ≤ t) (hp : 0 ≤ p) (hw : ∀ X, 0 ≤ w X)
    (hz : ‖z‖ ≤ 2^X.card ∧ ‖z-1‖ ≤ δ*2^X.card)
    (he : JetBd h κ X (fun φ => T φ - U φ) (δ*t * rawCost w p X))
    (hu : JetBd h κ X U (t*w X)) (hb : JetBd h κ X (U-B) (δ*t*w X)) :
    JetBd h κ X (fun φ => z*T φ-B φ) (δ*t*totalCost w p X) ∧
    JetBd h κ X (fun φ => z*T φ) (t*totalCost w p X) := by
  have hδp := hδ.1.le
  have hs := hw X
  have hc : 0 ≤ rawCost w p X := ActBound.nact_nonneg (object_nonneg hw hp) X
  have hx : totalCost w p X = 2^X.card * rawCost w p X + 2*(2^X.card * w X) := rfl
  have hpow := one_le_pow₀ (n := X.card) (one_le_two (α := ℝ))
  have h₁ := mul_le_mul_of_nonneg_right hz.1 (by positivity : 0 ≤ δ*t*rawCost w p X)
  constructor
  · refine ((((he.smul z).add (hu.smul (z-1))).add hb).mono
      (c := δ*t*totalCost w p X) ?_).congr ?_
    · rw [hx]
      have h₂ := mul_le_mul_of_nonneg_right hz.2 (by positivity : 0 ≤ t*w X)
      linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ δ*t*w X)]
    intro φ _
    rw [Pi.sub_apply]; ring
  refine (((he.smul z).add (hu.smul z)).mono (c := t*totalCost w p X) ?_).congr ?_
  · rw [hx]
    have h₂ := mul_le_mul_of_nonneg_right hz.1 (by positivity : 0 ≤ t*w X)
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hδ.2
      (by positivity : 0 ≤ 2^X.card * t * rawCost w p X),
      show 0 ≤ 2^X.card * t * w X by positivity]
  intro φ _; ring

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  (A : D.Dynamics P ε) (J : A.S.rg.Shell) (y : A.S.rg.Point) [NeZero P.L]
  (γ : Measure Sm) (V : Activities (a*P.L)) (j : Sm → ℂ) (W : Activities (a*P.L))

def extracted (X : Finset (Volume.Site a)) (φ : Sm) :=
  Extraction.act Adj spanAt (options a)
    (changed (baseLog A J y) (counterLog A J y) (marked A J y γ V j W) (plain A J y γ V) φ) X

lemma forward_eq (X : Finset (Volume.Site a)) {φ : Sm} (hp : φ ∈ DCutoff.periodicSet a) :
    forward A J y γ V j W X φ = vacuum A J y X * extracted A J y γ V j W X φ := by
  have hv : (portion A J y a φ).vac = (portion A J y a 0).vac := rfl
  have hw : (portion A J y a φ).grouped = fun i => Complex.exp (baseLog A J y φ i) :=
    funext (grouped A J y hp)
  have hf : (portion A J y a φ).factor = fun Z i => Complex.exp (counterLog A J y φ Z i) := rfl
  rw [forward,Slice.linear,Pi.sub_apply,Slice.output,Slice.output,← mul_sub,hv,hw,hf,
    Mesh.Quotient.Marks.difference]
  rfl

theorem b11 (ha : 29 ≤ a) (hy : A.S.rg.Adm (A.S.rg.input y))
    (hδ : δ ∈ Set.Ioc (0:ℝ) 1) (ht : 0 ≤ t) (hp : 0 ≤ p) (hR : 1 < diskRadius A)
    (hv : diskRate (diskRadius A) ≤ δ*p) (hz : P.CL * (D.center P.L ε)^2 ≤ δ/2)
    {i : Volume.Site (a*P.L)} (hi : At i W) (hw : ∀ X, 0 ≤ w X)
    (hj : ∀ X, JetBd A.S.rg.h P.κ X (fun φ => plain A J y γ V φ X) (δ*w X) ∧
      JetBd A.S.rg.h P.κ X (change A J y γ V j W X) (t*w X) ∧
      JetBd A.S.rg.h P.κ X (change A J y γ V j W X - direct A J y γ j W X) (δ*t*w X))
    (X : Finset (Volume.Site a)) :
    JetBd A.S.rg.h P.κ X (forward A J y γ V j W X - direct A J y γ j W X)
      (δ*t*totalCost w p X) ∧
    JetBd A.S.rg.h P.κ X (forward A J y γ V j W X) (t*totalCost w p X) := by
  have hd := disk A J y ha hy
  have he := extraction_tail (H := plain A J y γ V) (J := marked A J y γ V j W) hd hR hp
    hδ ht hv hw (fun Y => (hj Y).1) (fun Y => (hj Y).2.1) (marked_off A J y γ V hi j) X
  have hcost := vacuum_cost A J y ha hy hδ hz X
  have herr := adjust (T := extracted A J y γ V j W X) (U := change A J y γ V j W X)
    hδ ht hp hw hcost he (hj X).2.1 (hj X).2.2
  refine ⟨herr.1.congr ?_,herr.2.congr ?_⟩
  · intro φ hφ
    rw [Pi.sub_apply,forward_eq A J y γ V j W X hφ]
  exact fun _ hφ => (forward_eq A J y γ V j W X hφ).symm

end
end ConformalQFT.Lattice.Bridge.Response
