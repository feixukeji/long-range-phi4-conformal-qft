import ConformalPhi4.WardEndValue

/-! The projection of Limit.Input used for unit normalization on a single
orbit. The two depths are explicit, so the comparison requires only the
zeroth and first equations for propagation. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
namespace EndPoint
open Volume Polymer
open scoped SchwartzMap

def blocks (r : ℕ) := (Tiling.box 0 r).image (Blk.mk 0)

def potentialAt (A : D.Dynamics P ε) (g m : ℝ) (i : ℕ) : Data A :=
  fun _ φ => potential Set.univ (A.input g m i).g (A.input g m i).m
    ((A.J.D.C : E3 → ℝ) 0) φ

def unitMark (A : D.Dynamics P ε) (g m : ℝ) (i : ℕ) (Y : Finset Blk) : Data A :=
  fun X φ => Ins.unitA (Tch P.L) X
    (fun x => Complex.exp (-BMS.Unit.eval (potentialAt A g m i) φ {x}))
    (BMS.Unit.eval (A.bulkInput g m i) φ) Y X

def boxRatio (A : D.Dynamics P ε) (g m : ℝ) (i : ℕ) (X : Finset Blk)
    (r : ℕ) (φ : Sm) : ℂ :=
  let eval := fun (w : Data A) Y => w Y (restrictSmooth A.S.rg.σ A.S.rg.hσ Y φ)
  let out := Ins.gOut (Tch P.L) (blocks r)
    (fun x => Complex.exp (-eval (potentialAt A g m i) {x})) (eval (A.bulkInput g m i))
  out X / out ∅

def hole (A : D.Dynamics P ε) (g m : ℝ) (i : ℕ) (X : Finset Blk) :=
  limUnder atTop (fun r => boxRatio A g m i X r 0)

def terminal (A : D.Dynamics P ε) (g m : ℝ) (i : ℕ) :=
  terminalSum (A := A) (hole A g m i)

lemma unit_eq {K : Family A} (hK : values K = A.bulkInput g m k) (Y : Finset Blk) :
    unitMark A g m k Y = BMS.Unit.mark P.L (A.physicalWeight g m k) K Y := by
  funext X φ
  have he (x) : Complex.exp (-BMS.Unit.eval (potentialAt A g m k) φ {x}) =
      BMS.Unit.cell (A.physicalWeight g m k) φ x := by
    by_cases hx : x ∈ X
    · rw [BMS.Unit.eval,dif_pos (singleton_subset_iff.mpr hx),BMS.Unit.cell,dif_pos hx]; rfl
    rw [BMS.Unit.eval,dif_neg (mt singleton_subset_iff.mp hx),BMS.Unit.cell,dif_neg hx,neg_zero,
      Complex.exp_zero]
  have hv : BMS.Unit.eval (A.bulkInput g m k) φ = fun Z => readSub K Z φ := by
    rw [← hK]; rfl
  rw [unitMark,funext he,hv,← BMS.Unit.eval_mark φ (Subset.refl _),BMS.Unit.eval,dif_pos (Subset.refl _)]
  rfl

def depth (a : Bool) : ℕ := if a then 1 else 0

def start (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (a : Bool) : Data A :=
  let v : Data A := fun X φ => unitMark A g m n {Δ₀} X
    (φ + restrictSmooth A.S.rg.σ A.S.rg.hσ X 0)
  if a then relabelRemainder P.L 0 1 (oneMark A g m n 0 v) else v

def variance (D : DCutoff) (Δ : ℝ) (L n m : ℕ) (f : 𝓢(R3,ℝ)) :=
  ∫ x, f x * ∫ y, D.P Δ ((L:ℝ)^m)⁻¹ ((L:ℝ)^n) (x-y) * f y

/-- The bound from Terminal and SingleFormula at f = H = 0 on {Δ₀}.
The IsCut witness is supplied by the critical family. -/
structure Input (A : D.Dynamics P ε) (g m : ℝ) : Prop where
  bound : ∀ i, EndBound (hole A g m i)
  single : ∀ n a (ν : ℕ → Measure (ConformalPhi4.Field R3)),
    (∀ q, D.IsCut (scalingDimension ε) g m P.L n (depth a) q (ν q)) →
    Tendsto (fun q => ∫ φ, Real.exp (φ (0 : 𝓢(R3,ℝ))) ∂ν q) atTop
      (𝓝 (Real.exp (variance D (scalingDimension ε) P.L n (depth a) 0 / 2) *
        (terminal A g m (n+depth a) (start A g m n a)).re))

def Cuts (_A : D.Dynamics P ε) (g m : ℝ) :=
  ∀ n i q, ∃! ν, D.IsCut (scalingDimension ε) g m P.L n i q ν

theorem Input.normalized (I : Input A g m) (cuts : Cuts A g m) (n : ℕ) (a : Bool) :
    (terminal A g m (n+depth a) (start A g m n a)).re = 1 := by
  choose ν hν using fun q => (cuts n (depth a) q).exists
  have h := I.single n a ν hν
  have ht (q) : (∫ φ, Real.exp (φ (0 : 𝓢(R3,ℝ))) ∂ν q) = 1 := by
    obtain ⟨_,_,_,_,_,_,hp,_⟩ := hν q
    simp
  have hv : variance D (scalingDimension ε) P.L n (depth a) 0 = 0 := by simp [variance]
  simp only [ht,hv,zero_div,Real.exp_zero,one_mul] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

end EndPoint
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
