import ConformalPhi4.Volume.Transfer
import ConformalPhi4.Volume.LiftWeights

/-! The complete local B9/B11 formula on ordinary block indices. A fixed
background and all corners are transported by the same combinatorial map.
In the noise integral one can then use the autonomous law. -/
open MeasureTheory Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Tiling Cluster BMS Polymer Extraction Reblock Classical

local instance (priority := high) stepEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _
variable {a L : ℕ} [NeZero a] [NeZero L] {X : Finset (Site a)} {f : Site a → Grid}

namespace Slice

variable (s : Slice a L) (γ : Measure Sm) (K : Pol (a*L) (Sm → ℂ))

def onBlocks (Z : Finset Blk) := finiteStep L γ (nb Z) s.blockV
  (K ∘ project (a*L)) (s.p ∘ residue (a*L)) s.blockF s.blockE Z

variable (h : Lift X f) (he : ∀ x, reduce a (f x) = x) (ha : 29 ≤ a)
    (ho : Odd L) (hL : 1 < L)
include h he ha ho hL

lemma fluct_eq (Y : Finset (Site a)) (hy : Y ⊆ X) :
    fluctStep L γ (kids L (nb (X.image (upper f)))) s.blockV
      (K ∘ project (a*L)) (s.p ∘ residue (a*L)) (Y.image (upper f)) = s.integrated γ K Y := by
  rw [fluctStep,h.fluctuation he (by omega) ho hL _ _ _ _ Y hy]
  have h₁ : s.blockV ∘ lower L f = s.v := funext fun x => congrArg s.v (residue_lower he x)
  have h₂ : (K ∘ project (a*L)) ∘ image (lower L f) = K :=
    funext fun Y => congrArg K (project_section (residue_lower he) Y)
  have h₃ : (s.p ∘ residue (a*L)) ∘ lower L f = s.p :=
    funext fun x => congrArg s.p (residue_lower he x)
  rw [h₁,h₂,h₃]
  rfl

set_option maxHeartbeats 900000 in
theorem onBlocks_eq :
    s.onBlocks γ K (X.image (upper f)) = s.output γ K X := by
  have hE : (∏ i ∈ X.image (upper f), Complex.exp (s.blockE i)) = ∏ i ∈ X, s.vac i := by
    rw [prod_image (upper_inj he).injOn]
    exact prod_congr rfl fun i _ => s.blockE_eq he ho ha i
  have hS : ∀ W ∈ (small a).filter (· ⊆ X), W ⊆ X := fun _ hw => (mem_filter.mp hw).2
  unfold onBlocks finiteStep output
  dsimp only
  rw [hE,image_kids ho (nb_lev (upper_level _ _))]
  refine congrArg ((∏ i ∈ X, s.vac i)⁻¹ * ·) ?_
  rw [Reindex.restrict_extract (self_nb _),Reindex.restrict_extract (subset_univ X),
    h.small_sets he hL.le,
    Reindex.extract_image (upper_inj he) (h.upper_contact hL.le) hS]
  refine Reindex.extract_congr (fun i hi => s.blockGrouped_eq h he ho hi)
    (fun i hi => s.blockNew_eq h he ho ha hi) (s.fluct_eq γ K h he ha ho hL) ?_ ?_
  · exact fun W _ i _ => s.blockF_eq he W i
  · intro W _ i _
    change Complex.exp (-s.blockF (W.image (upper f)) (upper f i)) = (s.factor W i)⁻¹
    rw [Complex.exp_neg,s.blockF_eq he]

end Slice

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  [NeZero P.L] {γ : Measure Sm} {s : Slice a P.L} {K K' : Pol (a*P.L) (Sm → ℂ)}
  {p : Site (a*P.L) → Sm → ℂ}

theorem Lift.finiteStep (h : Lift X f) (A : D.Dynamics P ε) (ha : 29 ≤ a)
    (law : ShellLaw D (scalingDimension ε) a P.L γ)
    (hk : ∀ Y, Y.image (parent a P.L) ⊆ X → Copy P.L X f (K Y) (K' Y))
    (hp : ∀ i, parent a P.L i ∈ X → Copy P.L X f (s.p i) (p i)) :
    s.output γ K X =
      ({s with p := p} : Slice a P.L).onBlocks A.J.M.P K' (X.image (upper f)) := by
  obtain ⟨hf,he⟩ := h.extend
  have hu : X.image (upper f) = X.image (upper (Volume.extend X f)) := by
    exact image_congr fun x hx => by simp [upper,Volume.extend,show x ∈ X from hx]
  rw [h.output A (by omega) law hk hp,hu,
    Slice.onBlocks_eq _ _ _ hf he ha P.odd (by exact_mod_cast P.L1)]


theorem Lift.finiteStep_exists (h : Lift X f) (A : D.Dynamics P ε) (ha : 29 ≤ a)
    (law : ShellLaw D (scalingDimension ε) a P.L γ)
    (hk : ∀ Y, K Y ∈ localRing P.L (Y.image (parent a P.L)))
    (hp : ∀ i, s.p i ∈ localRing P.L {parent a P.L i}) :
    ∃ (H : Pol (a*P.L) (Sm → ℂ)) (r : Site (a*P.L) → Sm → ℂ),
      (∀ Y, Y.image (parent a P.L) ⊆ X → Copy P.L X f (K Y) (H Y)) ∧
      (∀ i, parent a P.L i ∈ X → Copy P.L X f (s.p i) (r i)) ∧
      s.output γ K X = ({s with p := r} : Slice a P.L).onBlocks A.J.M.P H (X.image (upper f)) := by
  obtain ⟨H,r,hH,hr,_⟩ := h.output_exists A (by omega) law hk hp
  exact ⟨H,r,hH,hr,h.finiteStep A ha law hH hr⟩

end
end ConformalPhi4.Volume
