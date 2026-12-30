import ConformalPhi4.WardOutput

/-! Real linear maps between anchored normed spaces. No completion is needed. -/
open MeasureTheory Finset Filter
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 1100000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}

namespace Output
variable {v u w : A.V y}

private theorem rep_combine {a b : ℝ} (h : v = a • u + b • w)
    (X) (φ) : A.representative v X φ =
      (a:ℂ) * A.representative u X φ + (b:ℂ) * A.representative w X φ := by
  rw [congrFun (rep_eq v) X,congrFun (rep_eq u) X,congrFun (rep_eq w) X,h]
  simp only [Submodule.coe_add,Submodule.coe_smul_of_tower,Pi.add_apply,Pi.smul_apply,
    Complex.real_smul]

private theorem relabel_combine {a b : ℝ}
    {f f₁ f₂ : RemainderData A.S.rg.σ A.S.rg.hσ}
    {v u w : A.V (parentMark P.L y)}
    (h : v.val = relabelRemainder P.L 0 1 f)
    (h₁ : u.val = relabelRemainder P.L 0 1 f₁)
    (h₂ : w.val = relabelRemainder P.L 0 1 f₂)
    (hf : ∀ X, IsPoly P.L 1 X → ∀ φ, f X φ = (a:ℂ)*f₁ X φ + (b:ℂ)*f₂ X φ) :
    v = a • u + b • w := by
  apply Subtype.ext
  change v.val = a • u.val + b • w.val
  rw [h,h₁,h₂]
  funext X φ
  simp only [relabelRemainder,Pi.add_apply,Pi.smul_apply,Complex.real_smul]
  split_ifs with hx
  · exact hf _ (isPoly_blockAtLayer P.odd.pos hx) _
  · simp

theorem linear (H : A.Critical g m) (he : P.A*ε ≤ 1)
    (o : Output g m k v) (o₁ : Output g m k u) (o₂ : Output g m k w)
    {a b : ℝ} (h : v = a • u + b • w) :
    o.free = a • o₁.free + b • o₂.free ∧ o.main = a • o₁.main + b • o₂.main := by
  have he₁ (X) (φ) : o₁.K X φ = o.K X φ :=
    congrFun (congrFun (o₁.bulk.trans o.bulk.symm) X) φ
  have he₂ (X) (φ) : o₂.K X φ = o.K X φ :=
    congrFun (congrFun (o₂.bulk.trans o.bulk.symm) X) φ
  constructor
  · refine relabel_combine o.free_eq o₁.free_eq o₂.free_eq fun X _ =>
      o.line.marked_linear o₁.line o₂.line A.local_est P.κp.le A.alpha_nonneg
        A.S.pos (H.couplings he k) A.radius_pos he₁ he₂ (H.bulk_finite he o.bulk)
        (rep_field u) (rep_field w) (rep_anchor u) (rep_anchor w) (rep_combine h) X
  · exact relabel_combine o.main_eq o₁.main_eq o₂.main_eq
      (o.line.bare_linear o₁.line o₂.line A.local_est P.κp.le A.alpha_nonneg A.radius_pos
        (rep_field u) (rep_field w) (rep_anchor v) (rep_anchor u) (rep_anchor w) (rep_combine h))

theorem unique (H : A.Critical g m) (he : P.A*ε ≤ 1)
    (o o' : Output g m k v) : o.free = o'.free ∧ o.main = o'.main := by
  simpa using linear H he o o' o' (a := 1) (b := 0) (by simp)
end Output

structure Operators (A : D.Dynamics P ε) (g m C B : ℝ) (k : ℕ) (y : Blk) where
  free : A.V y →ₗ[ℝ] A.V (parentMark P.L y)
  main : A.V y →ₗ[ℝ] A.V (parentMark P.L y)
  realize : ∀ v, ∃ o : Output g m k v, free v = o.free ∧ main v = o.main
  free_h : ∀ v, Anchored.size (free v) ≤ C * Anchored.size v
  free_star : ∀ v, Anchored.starNorm (free v) ≤ C * A.mixInput v
  err_h : ∀ v, Anchored.size (free v - main v) ≤ B * ε^(1/4:ℝ) * Anchored.size v
  err_star : ∀ v, Anchored.starNorm (free v - main v) ≤ B * ε * A.mixInput v

theorem Critical.operators (H : A.Critical g m) (he : P.A*ε ≤ 1)
    (hf : D.MarkedBound P 10 ε C) (hr : D.RestBound P 10 ε B)
    (hC : 0 < C) (hB : 0 < B) (k : ℕ) (y : Blk) :
    Nonempty (Operators A g m C B k y) := by
  choose o ho using (H.output hf hr hC hB k (y := y))
  have hadd (u v : A.V y) := Output.linear H he (o (u+v)) (o u) (o v)
    (a := 1) (b := 1) (by simp)
  have hsm (a : ℝ) (u : A.V y) := Output.linear H he (o (a • u)) (o u) (o u)
    (a := a) (b := 0) (by simp)
  exact ⟨⟨{ toFun := fun v => (o v).free,
             map_add' := fun u v => by simpa using (hadd u v).1,
             map_smul' := fun a v => by simpa using (hsm a v).1 },
           { toFun := fun v => (o v).main,
             map_add' := fun u v => by simpa using (hadd u v).2,
             map_smul' := fun a v => by simpa using (hsm a v).2 },
           fun v => ⟨o v,rfl,rfl⟩,fun v => (ho v).1,fun v => (ho v).2.1,
           fun v => (ho v).2.2.1,fun v => (ho v).2.2.2⟩⟩

namespace Operators

/-- Explicitly use the topology of the physical norm on each space. -/
def NormContinuous {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (f : X → Y) : Prop := Continuous f

private theorem bounded_pair {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℝ X] [NormedSpace ℝ Y] (f p : X →ₗ[ℝ] Y)
    (hf : ∀ v, ‖f v‖ ≤ C * ‖v‖) (hr : ∀ v, ‖f v - p v‖ ≤ B * ‖v‖) :
    NormContinuous f ∧ NormContinuous p := by
  have hc := (f.mkContinuous C hf).continuous
  have hd := ((f-p).mkContinuous B hr).continuous
  have h : Continuous ⇑(f - (f-p)) := hc.sub hd
  rw [sub_sub_cancel] at h
  exact ⟨hc,h⟩

theorem continuous (T : Operators A g m C B k y) :
    letI := Anchored.normedAdd (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
      (κ := P.κ) (y := y) P.odd.pos
    letI := Anchored.normedAdd (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
      (κ := P.κ) (y := parentMark P.L y) P.odd.pos
    NormContinuous T.free ∧ NormContinuous T.main := by
  let i := Anchored.normedAdd (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
    (κ := P.κ) (y := y) P.odd.pos
  let j := Anchored.normedAdd (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
    (κ := P.κ) (y := parentMark P.L y) P.odd.pos
  let a := Anchored.normedSpace (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
    (κ := P.κ) (y := y) P.odd.pos
  let b := Anchored.normedSpace (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
    (κ := P.κ) (y := parentMark P.L y) P.odd.pos
  exact @bounded_pair C (B*ε^(1/4:ℝ)) _ _ i j a b T.free T.main T.free_h T.err_h

end Operators

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
