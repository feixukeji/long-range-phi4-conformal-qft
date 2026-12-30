import ConformalQFT.BridgeAgreeSeed

/-! Both values in the finite difference are computed on the same
lift. The periodic mark is compared on every subset of the children;
the ordinary mark reads only the observations on this lift. -/
namespace ConformalQFT.Lattice.Bridge.Agree
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (Activities Lift project block upper lower parent down inNoise Copy nextRegion)
open DCutoff (periodicSet)
open Mesh.Quotient (insertNoise)
open Mesh.Quotient.Ordinary (Reads raised raised_eq children_subset previous_level observe_mark
  inside SourceOn InWindow in_range applyMark)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6400
set_option Elab.async false
attribute [local instance high] siteEq
attribute [local irreducible] Volume.lifted BMS.finiteStep Volume.Slice.output

variable {a L : ℕ} {B X : Finset Blk} {W : Mesh.Quotient.Ordinary.Mark}
    {j : Sm → ℂ} {φ : Sm} {f : Volume.Site a → Volume.Grid}

def Descends (L : ℕ) (U : Activities (a*L)) (W : Mesh.Quotient.Ordinary.Mark)
    (X : Finset Blk) := ∀ Y ⊆ kids L (raised X), Same U W Y

lemma mark_copy [NeZero a] [NeZero L] {U : Activities (a*L)}
    (ho : Odd L) (hl : 1 < L) (ha : 3 ≤ a) (hf : Lift (project a X) f)
    (hex : (project a X).image (block 0 ∘ f) = X)
    (hu : Descends L U W X) (hw : Reads W) (hp : φ ∈ periodicSet a) (ε : ℝ)
    {T : Finset (Volume.Site (a*L))} (ht : T.image (parent a L) ⊆ project a X) :
    Copy L (project a X) f (inNoise (L := L) ε φ U T)
      (fun ζ => W (T.image (lower L f)) (down L ε φ + ζ)) := by
  have hy := children_subset ho hf hex ht
  constructor
  · intro ζ hz
    have hψ : down L ε φ + ζ ∈ periodicSet (↑(a*L):ℝ) := by
      rw [Nat.cast_mul]
      exact fun x z => congrArg₂ (· + ·) (Volume.down_periodic ho.pos hp ε x z) (hz x z)
    have hm := hu _ hy _ hψ
    have hT : T ⊆ Volume.children L (project a X) :=
      fun _ hi => Volume.mem_child_chart.mpr (ht (mem_image_of_mem _ hi))
    have eq : project (a*L) (T.image (lower L f)) = T :=
      ((hf.children ha ho hl).mono hT).project_blocks 0
    rw [eq] at hm
    exact hm
  refine observe_mark hw (previous_level ho hy) _ ?_ _
  intro b hb y h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
  exact Volume.inside_child ho (ht (mem_image_of_mem _ hi)) h

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
    (A : D.Dynamics P ε) (J : A.S.rg.Shell) (y : A.S.rg.Point)
    [NeZero a] [NeZero P.L] {γ : Measure Sm} {K U : Activities (a*P.L)}
    (ha : 29 ≤ a) (hy : A.S.rg.Adm (A.S.rg.input y)) (hg : GoodLaw A J a γ)
    (hk : Aligned A y J.D.cov.C K)

include ha hy hg hk in
theorem corners (hf : Lift (project a X) f) (hex : (project a X).image (block 0 ∘ f) = X)
    (hx : IsPoly P.L 0 X) (hd : nextRegion P.L B ⊆ X)
    (hj : SourceOn B j) (hw : Reads W) (hu : Descends P.L U W X) (hp : φ ∈ periodicSet a) :
    forward A J y γ K j U (project a X) φ =
      Mesh.Quotient.Ordinary.corner P.L ε (layer A J y) j W X φ -
      Mesh.Quotient.Ordinary.corner P.L ε (layer A J y) 0 0 X φ := by
  have hl : 1 < P.L := by exact_mod_cast P.L1
  have hconn := Volume.projected_conn (a := a) P.odd.pos hx
  have hm : Volume.Matches A K (stepInputK P.L 0 J.D.cov.C (A.S.rg.input y)) (project a X) f := by
    intro Y hY
    apply hk Y (Volume.childLift P.L f)
    apply (hf.children (by omega) P.odd hl).mono
    exact fun _ hi => Volume.mem_child_chart.mpr (hY (mem_image_of_mem _ hi))
  let V := layer A J y
  let η := down P.L ε φ
  let H := fun Y ζ => V.K Y (η+ζ)
  let H' := fun Y ζ => H Y ζ + j ζ * W Y (η+ζ)
  let R := inNoise (L := P.L) ε φ K
  let T := insertNoise P.L ε φ j U
  have hj' : Copy P.L (project a X) f j j :=
    ⟨fun _ _ => rfl,hj _ fun _ h => inside P.odd hf hex hd h⟩
  have hK := hm.copy (input_regular A J y hy) hp
  have h₁ := Bridge.corner A J y ha hy hg.1 hg.2.1 hf hconn φ hp (R+T) H'
    (fun Y hY => (hK Y (parent_subset hY)).add
      (hj'.mul (mark_copy P.odd hl (by omega) hf hex hu hw hp ε (parent_subset hY))))
  have h₀ := Bridge.corner A J y ha hy hg.1 hg.2.1 hf hconn φ hp R H
    (fun Y hY => hK Y (parent_subset hY))
  dsimp only at h₁ h₀
  rw [raised_eq hex] at h₁ h₀
  refine congrArg₂ (· - ·) h₁ ?_
  simp only [Mesh.Quotient.Ordinary.corner,Pi.zero_apply,zero_mul,add_zero]
  exact h₀

include ha hy hg hk in
theorem forward_eq (hs : Volume.Supported K) (hx : InWindow a (nextRegion P.L B) X)
    (hj : SourceOn B j) (hw : Reads W) (hu : Descends P.L U W X) (hr : Placed U B) :
    Same (forward A J y γ K j U) (applyMark P.L ε (layer A J y) B j W) X := by
  intro φ hp
  by_cases hX : IsPoly P.L 0 X ∧ nextRegion P.L B ⊆ X
  · obtain ⟨f,hf,he⟩ := hx.chart
    rw [applyMark,if_pos hX]
    exact corners A J y ha hy hg hk hf he hX.1 hX.2 hj hw hu hp
  have hz : forward A J y γ K j U (project a X) = 0 := by
    by_contra hh
    have h' := forward_placed A J y γ hs hr j
    exact hX (in_range hx h'.1 h'.2 P.odd.pos hh)
  rw [hz,applyMark,if_neg hX]
  rfl

end
end ConformalQFT.Lattice.Bridge.Agree
