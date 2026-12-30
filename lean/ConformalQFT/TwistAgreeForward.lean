import ConformalQFT.TwistAgreeCopy

/-! The two corners in the finite difference of a marked step. Both
integrations use the same lift, including the counterterms at the edge
of the prescribed output. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Ordinary
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (Level Lift project block parent upper lower down children Activities
  Carries Supported nextRegion)
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6600
set_option Elab.async false
attribute [local instance high] agreeEq
attribute [local irreducible] System.run meshPotential Shell.covariance Shell.fluctuation
  Volume.lifted BMS.finiteStep Volume.Slice.output

variable {a : ℕ} [NeZero a] {S : System} {X D : Finset Blk} {W : Mark}
    {φ : Sm} {g m : ℝ}

def markedK (S : System) (g m : ℝ) (k : ℕ) (J : Sm → ℂ) (W : Mark)
    (φ : Sm) (Y : Finset Blk) (ζ : Sm) :=
  wholeK S g m k φ Y ζ + J ζ * W Y (down S.L S.ε φ + ζ)

lemma to_corner (k : ℕ) (hsize : 29 ≤ a)
    (ht : ∀ z : Site, MeasurePreserving (shiftSmooth (Volume.offset z)) (S.P k) (S.P k))
    (h : S.Tuned g m) (hp : twistedField a φ) (X : Finset Blk) (J : Sm → ℂ) (W : Mark) :
    let t := slice S g m k a φ
    BMS.finiteStep S.L (S.P k) (nb (raised X)) t.blockV (markedK S g m k J W φ)
      (wholeP S g m k φ) t.blockF t.blockE (raised X) =
      corner S.L S.ε (layer S g m k) J W X φ := by
  intro t
  refine Volume.finiteStep_congr S.odd (raised_lev X) ?_ ?_ ?_ ?_ ?_
  · exact fun x _ => block_v S g m k hp x
  · exact fun _ _ => rfl
  · exact fun x _ => funext fun ζ => wholeP_eq S g m k φ ζ x
  · exact fun x hx _ hw => full_lift k hsize ht h hp (raised_lev X x hx) hw
  exact fun x hx => block_e k hsize ht h φ (raised_lev X x hx)

variable {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Set.Ioi (0:ℝ), t * F t ^ 2) = 1)
    {L : ℕ} (ho : Odd L) (hl : 43 ≤ L) (ha : Odd a) (hsize : 29 ≤ a)
    {ε κ c : ℝ} (he : ε ∈ Set.Ioc (0:ℝ) (1/5))
    {U : Activities (a*L)} {J : Sm → ℂ}

include hB hF hl hsize in
lemma corners (k : ℕ) {f : Volume.Site a → Volume.Grid}
    (hx : Lift (project a X) f) (hex : (project a X).image (block 0 ∘ f) = X)
    (hd : nextRegion L D ⊆ X) (hj : SourceOn D J) (hw : Reads W)
    (hu : Descends L U W X) (hp : twistedField a φ) :
    let S := actual hs hn ho he κ c
    let _ : NeZero S.L := ⟨S.odd.pos.ne'⟩
    S.Tuned g m → forward hs S g m k ha J U (project a X) φ =
      corner L ε (layer S g m k) J W X φ - corner L ε (layer S g m k) 0 0 X φ := by
  intro S inst h
  let _ : NeZero L := ⟨ho.pos.ne'⟩
  have ht (z : Site) : MeasurePreserving (shiftSmooth (Volume.offset z)) (S.P k) (S.P k) :=
    noise_shift hs hn (power_interval he) (by exact_mod_cast ho.pos : (1:ℝ) ≤ L) k z
  let V := torus hs S g m k (ha.mul S.odd)
  have hv : ∀ Y, Y.image (parent a L) ⊆ project a X → ∀ ψ, twistedField (↑(a*L):ℝ) ψ →
      V Y ψ = evalBulk S g m k (Y.image (lower L f)) ψ := by
    intro Y hy ψ hψ
    have hsub : Y ⊆ children L (project a X) :=
      fun _ hi => Volume.mem_child_chart.mpr (hy (mem_image_of_mem _ hi))
    have hchild := (hx.children (by omega) ho (by omega)).mono hsub
    exact torus_eq hs (ha.mul ho) hB hF hn he ho hl
      (hsize.trans (Nat.le_mul_of_pos_right _ ho.pos)) k hchild hψ h
  have hr (Y) : Regular (bulk S g m k Y) := bulk_regular hs hB hF hn he ho k Y h
  let R : Activities (a*L) := background hs S g m k ha φ
  let T : Activities (a*L) := insertNoise L ε φ J U
  let t : Volume.Slice a L := slice S g m k a φ
  have hK (Y : Finset (Volume.Site (a*L))) (hy : Y.image (parent a L) ⊆ project a X) :
      SignedCopy L (project a X) f (R Y) (wholeK S g m k φ (Y.image (lower L f))) :=
    copy_k hp hv hr Y hy
  have hKT (Y : Finset (Volume.Site (a*L))) (hy : Y.image (parent a L) ⊆ project a X) :
      SignedCopy L (project a X) f ((R+T) Y) (markedK S g m k J W φ (Y.image (lower L f))) :=
    plus_copy (hK Y hy) ((source_copy ho hx hex hd hj).mul
      (mark_copy ho (by omega) (by omega) hx hex hu hw hp ε hy))
  have hP := fun i hi => copy_p (S := S) g m k hx hp i hi
  have h₁ := block_formula (L := L) (t := t) (U := R+T) hs hB hF hn (power_interval he)
    ha ho hl hsize hx k (markedK S g m k J W φ) (wholeP S g m k φ) hKT hP
  have h₀ := block_formula (L := L) (t := t) (U := R) hs hB hF hn (power_interval he)
    ha ho hl hsize hx k (wholeK S g m k φ) (wholeP S g m k φ) hK hP
  have hz : markedK S g m k 0 0 φ = wholeK S g m k φ := by
    funext Y ζ
    simp only [markedK,Pi.zero_apply,zero_mul,add_zero]
  rw [raised_eq hex] at h₁ h₀
  have e₀ := to_corner k hsize ht h hp X 0 0
  dsimp only at e₀
  rw [hz] at e₀
  exact congrArg₂ (· - ·) (h₁.trans (to_corner k hsize ht h hp X J W)) (h₀.trans e₀)

include hB hF hl hsize in
theorem advance (k : ℕ) (hx : InWindow a (nextRegion L D) X)
    (hj : SourceOn D J) (hw : Reads W) (hu : Descends L U W X)
    (hc : Carries U D) (hr : Supported U) :
    let S := actual hs hn ho he κ c
    let _ : NeZero S.L := ⟨S.odd.pos.ne'⟩
    S.Tuned g m → Same (forward hs S g m k ha J U) (applyMark L ε (layer S g m k) D J W) X := by
  intro S inst h φ hp
  by_cases hX : IsPoly L 0 X ∧ nextRegion L D ⊆ X
  · obtain ⟨f,hf,he'⟩ := hx.chart
    rw [applyMark,if_pos hX]
    exact corners hs hB hF hn ho hl ha hsize he k hf he' hX.2 hj hw hu hp h
  have hL : 1 < S.L := by change 1 < L; omega
  have hc' := forward_carries hs (ha := ha) (S := S) (g := g) (m := m) (k := k)
    (W := U) hc J
  have hr' := forward_supported hs (ha := ha) (S := S) (g := g) (m := m) (k := k)
    (W := U) hL hr J
  have hz : forward hs S g m k ha J U (project a X) = 0 := by
    by_contra hh
    exact hX (in_range (L := L) hx hc' hr' ho.pos hh)
  rw [applyMark,if_neg hX,hz]
  rfl

end
end ConformalQFT.Lattice.Mesh.Quotient.Ordinary
