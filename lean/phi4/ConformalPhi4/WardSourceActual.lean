import ConformalPhi4.WardSourceBounds

/-! Support and parity of the exact one-mark corner. Each coarse anchor
is tested with its own choice of fine root. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Polymer Classical
set_option maxHeartbeats 1400000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  {A : D.Dynamics P ε} {g m : ℝ} {n : ℕ} {k K : Family A} {y : Blk} {B : Finset Blk}
open Dynamics Joint
attribute [local irreducible] Dg
variable {S : SourcePlan P} (R : S.Ready D ε) (H : A.Critical g m)
  (T : StepLine A.J.M P.odd (A.input g m n) K k y)
  (hK : values K = A.bulkInput g m n)
  (hk : Input A (2*P.κ) B k) (hy : y ∈ B)
open Source FluctuationLaw
variable {j : E3 → ℝ} {b : ℝ}
  (hr : Noise A.J.M.P (err A.J.M.P (smearSource j) 1) b)

namespace SourcePlan
include R H T hK hk hy hr in
theorem Ready.difference :
    oneMark A g m n j (values k) - oneMark A g m n 0 (values k) =
      response T (err A.J.M.P (smearSource j) 1) := by
  obtain ⟨⟨_,Q⟩,⟨_,_,_,Q'⟩,_⟩ := R.orbit A
  exact source_difference H R.small Q Q' T hK hk hy hr

include R H T hK hk hy hr in
theorem Ready.part_eq {s : ℂ} (hs : s = 1 ∨ s = -1) (hp : Parity A s (values k)) :
    part A s (oneMark A g m n j (values k) - oneMark A g m n 0 (values k)) =
      response T (evenErr A.J.M.P (smearSource j)) := by
  obtain ⟨⟨_,Q⟩,⟨_,_,_,Q'⟩,_⟩ := R.orbit A
  obtain ⟨h₀,hf,_⟩ := bulk_finite H R.small hK
  have hsym : ∀ X φ, K X (-φ) = K X φ := by
    intro X φ
    change values K X (-φ) = values K X φ
    rw [hK]
    exact stepInputK_neg (H.adm n).support (H.adm n).symmetry _ X φ
  rw [R.difference H T hK hk hy hr]
  funext X φ
  exact response_even (L := P.L) (e := ε) Q (by linarith [P.κp]) A.alpha_nonneg A.radius_pos
    T (H.couplings R.small n) Q' A.S.pos h₀ hk.2.1.1 (hk.off hy) hf hk.2.2.1 hsym hp hr hs X φ

include R H hk hr in
theorem Ready.at_mark (n : ℕ) :
    AtMark A 1 (cover P.L B) (oneMark A g m n j (values k)) := by
  obtain ⟨a,ha⟩ := hk.1.1.1
  obtain ⟨_,Q⟩ := (R.orbit A).1
  obtain ⟨K,T₀,⟨T⟩⟩ := R.line H hk ha n
  have ht := hk.zero_at H R.small Q (by linarith [P.κp]) n
  let d := oneMark A g m n j (values k) - oneMark A g m n 0 (values k)
  have hd : AtMark A 1 (cover P.L B) d := by
    obtain ⟨hs,_,hR,_⟩ := R.weighted H T T₀ hk ha hr
    have he : d = _ := R.difference H T T₀ hk ha hr
    refine ⟨he.symm ▸ hs,?_,he.symm ▸ hR⟩
    intro X hx φ
    obtain ⟨l,hl,hn⟩ := not_subset.mp hx
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hl
    obtain ⟨_,hK',⟨T'⟩⟩ := R.line H hk hc n
    rw [show d = _ from R.difference H T' hK' hk hc hr]
    exact (R.weighted H T' hK' hk hc hr).2.1 X hn φ
  have he : oneMark A g m n j (values k) = d + oneMark A g m n 0 (values k) :=
    (sub_add_cancel _ _).symm
  rw [he]
  refine ⟨fun X hx φ => ?_,fun X hx φ => ?_,fun X => (hd.2.2 X).add (ht.2.2 X)⟩
  · simp only [Pi.add_apply,hd.1 X hx,ht.1 X hx,add_zero]
  · simp only [Pi.add_apply,hd.2.1 X hx,ht.2.1 X hx,add_zero]

end SourcePlan
end
end ConformalPhi4.Volume
