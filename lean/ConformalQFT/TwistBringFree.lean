import ConformalQFT.TwistedResponse
import ConformalQFT.TwistGainUncovered

/-! Merging all unoccupied children into one potential on the coarse
patch. The mesh domain controls both rescaled couplings. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Marks
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving JetN
open Volume (along children)
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
attribute [local irreducible] System.run Shell.covariance meshPotential

variable {S : System} [NeZero S.L] {g m A : ℝ} {k a : ℕ} [NeZero a]
    {X : Finset (Volume.Site a)} {Y : Finset (Volume.Site (a*S.L))}

lemma free_bound (hA : 1 ≤ A) (hc : ∀ j, CovBound (depth S j) A (C S j))
    (h : scales S g k A) (hu : inStage S g m k A)
    (hw : S.c ≤ Gain.radiusCap hA) (hx : (S.stage g k).x ≤ Gain.couplingCap hA)
    (hy : Y ⊆ children S.L X) {φ f : Sm} (hp : twistedField a φ)
    (hf : Direction (S.stage g k).h X f) :
    let F := along (Gain.freePart S g m k X Y) φ f
    ContDiff ℝ 9 F ∧ Jn 9 F 0 ≤ 2^X.card := by
  let s := S.stage g k
  have hh : s.x*s.h^4 ≤ (Gain.radiusCap hA)^4 :=
    (BMS.Order.radius_fourth h.dp S.c).trans_le (pow_le_pow_left₀ h.cp.le hw _)
  have hs : s.x/2 ≤ (coupling S g m k).re ∧ ‖coupling S g m k‖ ≤ 3*s.x ∧
      ‖scaledMass S g m k‖ ≤ s.x := by
    unfold coupling scaledMass d
    rw [Contour.dimension]
    exact h.scaled S.odd.pos hu.1
  let M := depth S k * S.L
  let I := region (depth S k) (Gain.below S.L Y)
  have hd := Gain.stable_line hA (show Odd M from (S.odd.pow).mul S.odd) I
    (le_refl (1:ℝ)) h.dp (by simpa only [one_pow,mul_one] using hx) hs.1 hs.2.1
    (by simpa only [one_pow,mul_one] using hs.2.2 : ‖scaledMass S g m k‖ ≤ s.x*1^2)
    (hc (k+1) 0).1 h.hp hh (Gain.patch X φ) (Gain.patch X f)
    (Gain.patch_dir (X := X) hf h.hp.le)
  have he : along (Gain.freePart S g m k X Y) φ f = fun t : ℝ =>
      Complex.exp (-meshPotential M I (coupling S g m k) (scaledMass S g m k) (C S (k+1) 0)
        (Gain.patch X φ + t • Gain.patch X f)) := by
    funext t
    rw [along,Gain.free_eq g m k hy (hf.line hp t),map_add,map_smul]
  rw [he]
  have hcard : (Gain.blocks X).card = X.card :=
    card_image_of_injective _ (Volume.upper_inj Volume.reduce_rep)
  rw [hcard] at hd
  exact ⟨hd.1,hd.2.trans (mul_le_of_le_one_right (by positivity) (Gain.decay_one h.dp M I _))⟩

end
end ConformalQFT.Lattice.Mesh.Quotient.Marks
