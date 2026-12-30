import ConformalPhi4.WardBlockRotateExtract

/-! Covariance of periodic activities, including winding sets. -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins Cluster
open Dynamics FSp FluctuationLaw
set_option maxHeartbeats 800000
set_option maxRecDepth 3000
local instance (priority := high) rotKEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _
variable {a L : ℕ} [NeZero a] [NeZero L] {φ ψ : Sm} {t : Grid}

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g m C B}
  [NeZero P.L]
open Reblock
variable (hc : A.Critical g m) (ha : 29 ≤ a) (hp : φ ∈ periodicSet a)

include hp ha in
lemma integrate_rot (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (t : Grid)
    (Y : Finset (Site a))
    (ih : ∀ X ψ, ψ ∈ periodicSet (↑(a*P.L):ℝ) →
      torusK A g m n (a*P.L) (X.image (rot _ (stretch P.L t)))
        (shiftSmooth (offset (stretch P.L t)) ψ) = torusK A g m n (a*P.L) X ψ) :
    let S := actual a A g m n φ
    let S' := actual a A g m n (shiftSmooth (offset t) φ)
    S'.integrated (lawAt A a) (noiseK a A g m n (shiftSmooth (offset t) φ)) (Y.image (rot a t)) =
      S.integrated (lawAt A a) (noiseK a A g m n φ) Y := by
  intro S S'
  let f := rot (a*P.L) (stretch P.L t)
  let E := fun H : Sm → ℂ => ∫ ζ, H ζ ∂lawAt A a
  let K := noiseK a A g m n φ
  let K' := noiseK a A g m n (shiftSmooth (offset t) φ)
  have h := Reindex.fluct (Λ := univ) f.injective (rot a t).injective (rot_parent t)
    (fun i _ j _ => rot_adj _ i j) (fun i _ j _ => rot_adj _ i j) E S'.v K' S'.p Y
  unfold f at h
  erw [rot_univ] at h
  refine h.trans ?_
  have he : S'.v ∘ f = S.v := funext fun i => v_rot hp _ _ _ _ _ _
  change 𝒮 _ _ _ _ _ (S'.v ∘ f) _ _ _ = _
  rw [he]
  unfold Slice.integrated 𝒮 Extraction.act
  refine sum_congr rfl fun C _ => ?_
  unfold wgt
  split
  swap
  · rfl
  refine congrArg (· * _) ?_
  unfold E
  rw [← shift_shell (lawAt_spec A a) (offset (stretch P.L t))]
  refine integral_congr_ae ?_
  filter_upwards [(lawAt_spec A a).2.2.2.2] with ζ hz
  rw [side_shell (by omega : 3 ≤ a),← Nat.cast_mul] at hz
  simp only [Pi.mul_apply,Finset.prod_apply,Function.comp_apply]
  refine congrArg₂ (· * ·) (prod_congr rfl fun X _ => ?_)
    (prod_congr rfl fun i _ => p_rot hp A g m n t i hz)
  have h₁ := ih X _ (down_add_periodic hp hz ε)
  rw [shift_add,shift_stretch,← down_shift P.odd.pos] at h₁
  unfold K' noiseK inNoise
  rw [shift_stretch]; exact h₁

include hc ha hp in
theorem torusK_rot (n : ℕ) (t : Grid) (Y : Finset (Site a)) :
    torusK A g m n a (Y.image (rot a t)) (shiftSmooth (offset t) φ) =
      torusK A g m n a Y φ := by
  induction n generalizing a t Y φ with
  | zero => rfl
  | succ n ih =>
    have ha' := ha.trans (Nat.le_mul_of_pos_right a P.odd.pos)
    have hm := integrate_rot ha hp A g m n t
      (ih := fun X _ h => ih ha' h (stretch P.L t) X)
    simp only [torusK,Slice.output]
    rw [prod_image (rot a t).injective.injOn]
    exact congrArg₂ (· * ·)
      (congrArg (·⁻¹) (prod_congr rfl fun i _ => vac_rot hc ha hp n t i))
      (rot_extract t Y (grouped_rot hp _ _ _ _ _)
        hm (fun _ hY _ hi => factor_rot hc ha hp n t hY hi) (new_rot hc ha hp n t))

include hc ha hp in
lemma density_rot (n : ℕ) (t : Grid) :
    density₀ a A g m n (shiftSmooth (offset t) φ) = density₀ a A g m n φ :=
  gas_rot t (fun i => bare_rot hp _ _ _ _ i) (torusK_rot hc ha hp n t)

end
end ConformalPhi4.Volume
