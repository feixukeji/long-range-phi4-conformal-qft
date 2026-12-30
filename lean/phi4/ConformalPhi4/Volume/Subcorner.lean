import ConformalPhi4.Volume.Readable

/-! The window for transferring the noise law may be larger than the
target polymer. In particular it always has room for the source. -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {a : ℕ} [NeZero a]
  {X Y : Finset (Site a)} {f : Site a → Grid} {φ : Sm} {γ : Measure Sm} {j : E3 → ℝ}
  {k k' : Data A} {w w' : Activities (a*P.L)}
open Cluster
local instance (priority := high) subSiteEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

theorem Lift.subBlock (hx : Lift X f) (hy : Y ⊆ X) (A : D.Dynamics P ε) (ha : 29 ≤ a)
    (law : ShellLaw D (scalingDimension ε) a P.L γ)
    (H : Finset Blk → Sm → ℂ) (r : Blk → Sm → ℂ)
    {s : Slice a P.L} {K : Activities (a*P.L)}
    (hk : ∀ Z, Z.image (parent a P.L) ⊆ X →
      Copy P.L X f (K Z) (H (Z.image (lower P.L f))))
    (hp : ∀ i, parent a P.L i ∈ X → Copy P.L X f (s.p i) (r (lower P.L f i))) :
    s.output γ K Y = BMS.finiteStep P.L A.J.M.P (nb (Y.image (upper f)))
      s.blockV H r s.blockF s.blockE (Y.image (upper f)) := by
  let s' := {s with p := r ∘ lower P.L f}
  let K' := H ∘ image (lower P.L f)
  have he : s.output γ K Y = s'.output A.J.M.P K' Y := by
    unfold Slice.output
    exact congrArg (_ * ·) (extr_subset fun Z hz =>
      hx.integrated A (by omega) law (K' := K') (p := s'.p) hk hp Z (hz.trans hy))
  have h := hx.mono hy
  have hu : s'.output A.J.M.P K' Y = s'.onBlocks A.J.M.P K' (Y.image (upper f)) := by
    obtain ⟨hl,hs⟩ := h.extend
    have he : Y.image (upper f) = Y.image (upper (Volume.extend Y f)) := by
      exact image_congr fun x hx => by simp [upper,Volume.extend,show x ∈ Y from hx]
    rw [he,Slice.onBlocks_eq _ _ _ hl hs ha P.odd (by exact_mod_cast P.L1)]
  rw [he,hu]
  unfold Slice.onBlocks
  refine finiteStep_local P.odd (upper_level _ _) _ _ _ ?_ ?_
  · exact fun _ hz => congrArg H (h.lower_project P.odd hz)
  exact fun _ hi => congrArg r (h.lower_residue P.odd hi)

theorem Lift.subCorner (hx : Lift X f) (hy : Y ⊆ X) (hc : Cluster.Conn Adj Y)
    (ha : 29 ≤ a) (h : A.Critical g m) (n : ℕ) (hp : φ ∈ periodicSet a)
    (law : ShellLaw D (scalingDimension ε) a P.L γ)
    (j : E3 → ℝ) (k k' : Data A) (u v : ℂ) {K : Activities (a*P.L)}
    (hk : ∀ Y, Y.image (parent a P.L) ⊆ X → Copy P.L X f (K Y)
      (fineCorner A g m n φ j k k' u v (Y.image (lower P.L f)))) :
    (actual a A g m n φ).output γ K Y =
      evalData A (corner A g m n j k k' u v) (Y.image (upper f)) φ := by
  refine (hx.subBlock hy A ha law (fineCorner A g m n φ j k k' u v) (fineP A g m n φ) hk ?_).trans
    (block_corner ha h n hp j k k' u v ((hx.mono hy).polymer hc P.odd.pos 1))
  intro i hi
  exact copy_p (by omega) P.odd hx (down_periodic P.odd.pos hp ε)
    A.S.rg.hσ (quartic A g m n) (massTerm A g m n) _ _ i hi


variable (hx : Lift X f) (hy : Y ⊆ X) (hc : Conn Adj Y) (ha : 29 ≤ a) (h : A.Critical g m)
    (n : ℕ) (hp : φ ∈ periodicSet a) (hj : Ward1.BC j) (hs : Inside j (liftedRegion P.L X f))
    (hm : Matches A w k X f) (hr : Readable A k)
    (hm' : Matches A w' k' X f) (hr' : Readable A k')
include hx hy hc ha h hp hj hs hm hr

theorem Lift.subCorners (hm' : Matches A w' k' X f) (hr' : Readable A k') (u v : ℂ) :
    (actual a A g m n φ).output (lawAt A a)
      (inNoise (L := P.L) ε φ (torusK A g m n (a*P.L)) +
        u • weighted A a j φ w + v • inNoise (L := P.L) ε φ w') Y =
    evalData A (corner A g m n j k k' u v) (Y.image (upper f)) φ := by
  refine hx.subCorner hy hc ha h n hp (lawAt_spec A a) _ _ _ _ _ ?_
  intro Y hy
  have b₀ := (hx.matches_bulk ha h n).copy (regular_bulk h n) hp Y hy
  have b₁ := (hx.weight A (by omega) (lawAt_spec A a) hj hs).mul (hm.read hr hp Y hy)
  have b₂ := hm'.read hr' hp Y hy
  have he := (b₀.add (b₁.const_mul u)).add (b₂.const_mul v)
  unfold fineCorner
  simp only [mul_assoc]
  exact he

theorem Lift.subOne :
    torusOne a A g m n j w Y φ =
      evalData A (relabelRemainder P.L 0 1 (oneMark A g m n j k)) (Y.image (block 0 ∘ f)) φ := by
  have hz : Matches A 0 0 X f := fun _ _ _ _ => rfl
  have hr₀ : Readable A 0 := fun _ _ _ _ _ => measurable_const
  have he := hx.subCorners hy hc ha h n hp hj hs hm hr hz hr₀
  have h₁ := he 1 0
  have h₀ := he 0 0
  simp only [one_smul,zero_smul,add_zero] at h₁ h₀
  rw [(hx.mono hy).relabel hc,torusOne,Slice.linear,Pi.sub_apply,h₁,h₀]
  rfl

include hm' hr' in
theorem Lift.subMerge :
    torusMerge a A g m n j w w' Y φ =
      evalData A (relabelRemainder P.L 0 1 (merge A g m n j k k')) (Y.image (block 0 ∘ f)) φ := by
  have he := hx.subCorners hy hc ha h n hp hj hs hm hr hm' hr'
  have h₁₁ := he 1 1
  have h₁₀ := he 1 0
  have h₀₁ := he 0 1
  have h₀₀ := he 0 0
  simp only [one_smul,zero_smul,add_zero] at h₁₁ h₁₀ h₀₁ h₀₀
  rw [(hx.mono hy).relabel hc,torusMerge,Slice.joint,Pi.add_apply,Pi.sub_apply,Pi.sub_apply,
    h₁₁,h₁₀,h₀₁,h₀₀]
  rfl

end
end ConformalPhi4.Volume

