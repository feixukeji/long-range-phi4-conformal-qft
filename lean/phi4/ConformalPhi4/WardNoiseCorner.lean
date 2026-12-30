import ConformalPhi4.WardNoiseBase
import ConformalPhi4.WardNoiseInside
import ConformalPhi4.WardCorner

/-! The weighted coefficient is precisely the change in the canonical
one-mark corner. The ordinary extraction is held fixed. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Polymer Classical
set_option maxHeartbeats 1400000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  {A : D.Dynamics P ε} {g m : ℝ} {n : ℕ} {k K : Family A} {y : Blk} {B : Finset Blk}
open Dynamics
variable {K₂ C₂ G₂ K₃ C₃ G₃ p : ℝ}
  (H : A.Critical g m) (he : P.A*ε ≤ 1)
  (Q : A.OnShell (2*P.κ) K₂ C₂ G₂ p)
  (Q' : LocalEstimates N.K₁ K₃ P.Kv C₃ P.A (2*(2*P.κ)) (2*P.κ') P.c (1/8) G₃
    6 P.L (by decide) ε (D.center P.L ε) 0 A.J.D A.J.M)
  (T : StepLine A.J.M P.odd (A.input g m n) K k y)
  (hK : values K = A.bulkInput g m n)
  (hk : Input A (2*P.κ) B k) (hy : y ∈ B)
  {j : E3 → ℝ} {b : ℝ}
  (hr : Joint.Noise A.J.M.P (Source.err A.J.M.P (FluctuationLaw.smearSource j) 1) b)

lemma bulk_finite (H : A.Critical g m) (he : P.A*ε ≤ 1)
    (hK : values K = A.bulkInput g m n) :
    SupportedOnPolymers P.L 0 (values K) ∧
    large A 0 0 (2*P.κ) (values K) ≠ ⊤ ∧ star A 0 0 (values K) ≠ ⊤ := by
  rw [hK]
  obtain ⟨hf,ht⟩ := H.input_bounds he n
  have hm := Dynamics.field_mono (A := A) (f := A.bulkInput g m n) (by linarith [P.κp] : P.κ ≤ 2*P.κ)
  exact ⟨stepInputK_supported _ (H.adm n).support,
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩) (hm.trans hf),
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩) ht⟩

include hk hy in
lemma Input.off (X) (hx : y ∉ X) (φ) : k X φ = 0 := hk.2.1.2.1 X (fun h => hx (h hy)) φ

include H he Q Q' T hK hk hy hr in
theorem source_corner :
    let r := Source.err A.J.M.P (FluctuationLaw.smearSource j) 1
    let v := Joint.slope P.odd ε A.J.D.cov A.J.M.P (A.input g m n) K k r
    corner A g m n j (values k) 0 1 0 = Joint.push P.L ε A.J.D.cov A.J.M.P
      (A.input g m n) (T.J 1) v 1 := by
  intro r v
  obtain ⟨hs,hf,_⟩ := bulk_finite H he hK
  have ha : 0 ≤ 2*P.κ := by linarith [P.κp]
  funext Z φ
  by_cases hz : IsPoly P.L 1 Z
  · have hf' := Joint.noisy_finite (L := P.L) (e := ε) Q ha A.alpha_nonneg A.radius_pos T
      (H.couplings he n) Q' hr A.S.pos hz hs hk.2.1.1 (hk.off hy) hf hk.2.2.1 φ
    refine Eq.trans ?_ hf'.symm
    have hr' (ζ) : 1 + (r ζ:ℂ) = (weight A j ζ:ℂ) := by
      simp [r,Source.err,weight]
    have hu (X) (ψ) (ζ) : A.bulkInput g m n X ψ + (weight A j ζ:ℂ) * values k X ψ =
        perturb K k (1+(r ζ:ℂ)) X ψ := by
      rw [hr',← hK]; rfl
    simp only [corner,if_pos hz,one_mul,zero_mul,add_zero,hu]
    rfl
  · simp only [corner,if_neg hz,Joint.push,Joint.post]

include H he Q Q' T hK hk hy hr in
theorem source_difference :
    oneMark A g m n j (values k) - oneMark A g m n 0 (values k) =
      Joint.response T (Source.err A.J.M.P (FluctuationLaw.smearSource j) 1) := by
  obtain ⟨hs,hf,_⟩ := bulk_finite H he hK
  have ha : 0 ≤ 2*P.κ := by linarith [P.κp]
  have h₀ : corner A g m n j (values k) 0 0 0 = corner A g m n 0 (values k) 0 0 0 := by
    funext Z φ
    simp only [corner,zero_mul]
  have hh := Joint.slope_off (L := P.L) (e := ε) Q ha A.alpha_nonneg A.radius_pos
    (H.couplings he n) Q' hr A.S.pos hs hk.2.1.1 (hk.off hy) hf hk.2.2.1 P.odd
  rw [Joint.response_at T hh,oneMark,oneMark,h₀,sub_sub_sub_cancel_right,
    source_corner H he Q Q' T hK hk hy hr,corner_output H T hK hk.2.1.1]
  rfl

end
end ConformalPhi4.Volume
