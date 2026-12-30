import ConformalPhi4.WardDoubleOrbit
import ConformalPhi4.WardLocalCorner
import ConformalPhi4.Volume.MarkInput

/-! Identification with the source-free corner in the volume interface. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Polymer Classical
set_option maxHeartbeats 900000

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  {A : D.Dynamics P ε} {g m : ℝ} {n : ℕ} {k K : Family A} {y : Blk} {B : Finset Blk}

lemma weight_zero (A : D.Dynamics P ε) (ζ : Sm) : weight A 0 ζ = 1 := by
  have he : FluctuationLaw.smearSource (0 : E3 → ℝ) = 0 := by
    funext x; simp [FluctuationLaw.smearSource]
  simp [weight,Source.factor,he,ProbabilityTheory.variance_zero]

theorem corner_output (H : A.Critical g m)
    (T : StepLine A.J.M P.odd (A.input g m n) K k y)
    (hK : values K = A.bulkInput g m n)
    (hk : SupportedOnPolymers P.L 0 (values k)) (z : ℂ) :
    corner A g m n 0 (values k) 0 z 0 = T.output z := by
  have hs : SupportedOnPolymers P.L 0 (fun X => K X) := by
    unfold values at hK
    rw [hK]; exact stepInputK_supported _ (H.adm n).support
  funext Z φ
  by_cases hz : IsPoly P.L 1 Z
  · rw [T.finite_output hs hk z hz φ]
    simp only [corner,if_pos hz,weight_zero,mul_one,zero_mul,add_zero]
    have he (X) (ψ) : A.bulkInput g m n X ψ + z * values k X ψ = perturb K k z X ψ := by
      rw [← hK]; rfl
    simp only [he]
    rfl
  · simp only [corner,if_neg hz,StepLine.output,extractBackground,extractionFor]
    erw [if_neg hz]

theorem oneMark_zero (H : A.Critical g m)
    (T : StepLine A.J.M P.odd (A.input g m n) K k y)
    (hK : values K = A.bulkInput g m n) (hk : SupportedOnPolymers P.L 0 (values k)) :
    oneMark A g m n 0 (values k) = T.marked := by
  rw [oneMark,corner_output H T hK hk,corner_output H T hK hk]
  rfl


open Dynamics
variable {a K₀ CL G p : ℝ}

def Input.vector (hk : Input A a B k) (hy : y ∈ B) : A.W a y :=
  ⟨values k,hk.2.1.1,fun _ hn => hk.2.1.2.1 _ (fun h => hn (h hy)),
    hk.2.1.2.2,hk.2.2.1,hk.2.2.2⟩

theorem Input.with_line (hk : Input A a B k) (hy : y ∈ B)
    (H : A.Critical g m) (he : P.A*ε ≤ 1)
    (E : A.OnShell a K₀ CL G p) (ha : P.κ ≤ a) (n : ℕ) :
    let v := hk.vector hy
    ∃ (Q : Family A) (T : StepLine A.J.M P.odd (A.input g m n) Q (rep v) y),
      values Q = A.bulkInput g m n ∧ oneMark A g m n 0 (values k) = T.marked := by
  intro v
  obtain ⟨Q,hQ,⟨T⟩⟩ := H.line_at he E ha n v
  have heq : values (rep v) = values k := rep_val v
  exact ⟨Q,T,hQ,(congrArg (oneMark A g m n 0) heq.symm).trans
    (oneMark_zero H T hQ (rep_poly v))⟩

theorem Input.zero_at (hk : Input A a B k)
    (H : A.Critical g m) (he : P.A*ε ≤ 1) (E : A.OnShell a K₀ CL G p)
    (ha : P.κ ≤ a) (n : ℕ) :
    AtMark A 1 (cover P.L B) (oneMark A g m n 0 (values k)) := by
  obtain ⟨b,hb⟩ := hk.1.1.1
  obtain ⟨Q,T,_,ht⟩ := hk.with_line hb H he E ha n
  refine ⟨ht.symm ▸ T.supported_marked,?_,ht.symm ▸ T.regular_marked⟩
  intro X hx φ
  obtain ⟨l,hl,hn⟩ := not_subset.mp hx
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hl
  obtain ⟨_,U,_,hu⟩ := hk.with_line hc H he E ha n
  exact (congrFun (congrFun hu X) φ).trans (U.off X hn φ)

end
end ConformalPhi4.Volume
