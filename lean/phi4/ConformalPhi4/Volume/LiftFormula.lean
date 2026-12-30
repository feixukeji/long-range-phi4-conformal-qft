import ConformalPhi4.Volume.BareLift

/-! B9 can use ordinary block inputs on the lifted children. There are
no evaluations of the noise differences outside the prescribed children. -/
open MeasureTheory Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Tiling BMS Reblock Extraction Classical

variable {L : ℕ} {Z : Finset Blk} {γ : Measure Sm}

lemma finiteStep_local (ho : Odd L) (hz : ∀ z ∈ Z, z.lev = 0+1)
    (v : Blk → ℂ) (F : Finset Blk → Blk → ℂ) (b : Blk → ℂ)
    {K H : Finset Blk → Sm → ℂ} {p r : Blk → Sm → ℂ}
    (hk : ∀ Y ⊆ kids L Z, K Y = H Y) (hp : ∀ i ∈ kids L Z, p i = r i) :
    BMS.finiteStep L γ (nb Z) v K p F b Z = BMS.finiteStep L γ (nb Z) v H r F b Z := by
  unfold BMS.finiteStep
  dsimp only
  refine congrArg ((∏ l ∈ Z, Complex.exp (b l))⁻¹ * ·) (extr_subset ?_)
  intro Y hy
  unfold fluctStep 𝒮 Extraction.act
  refine sum_congr rfl fun C hc => ?_
  have hocc : occ C ⊆ kids L Z := by
    intro x hx
    rw [mem_kids ho hz]
    apply hy
    rw [← (mem_filter.mp hc).2]
    exact mem_supp_cl hx
  have he : (∏ W ∈ C.toLeft, K W) = ∏ W ∈ C.toLeft, H W :=
    prod_congr rfl fun W hw => hk W fun i hi => hocc (mem_union_left _ (Polymer.mem_U.mpr ⟨W,hw,hi⟩))
  have he' : (∏ i ∈ C.toRight, p i) = ∏ i ∈ C.toRight, r i :=
    prod_congr rfl fun i hi => hp i (hocc (mem_union_right _ hi))
  rw [wgt,wgt,he,he']

variable {a : ℕ} [NeZero a] [NeZero L] {X : Finset (Site a)} {f : Site a → Grid}

lemma Lift.lower_residue (h : Lift X f) (ho : Odd L) {z : Blk}
    (hz : z ∈ kids L (X.image (upper f))) :
    lower L f (residue (a*L) z) = z := by
  have he : (Volume.children L X).image (lower L f) = kids L (X.image (upper f)) :=
    children_kids ho h
  rw [← he] at hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact congrArg _ (child_section h hx)

lemma Lift.lower_project (h : Lift X f) (ho : Odd L) {Y : Finset Blk}
    (hy : Y ⊆ kids L (X.image (upper f))) :
    (project (a*L) Y).image (lower L f) = Y := by
  rw [project,image_image]
  exact (image_congr (g := id) (fun z hz => h.lower_residue ho (hy hz))).trans image_id

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε : ℝ} [NeZero P.L] {s : Slice a P.L} {K : Pol (a*P.L) (Sm → ℂ)}

local instance (priority := high) formulaEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

theorem Lift.blockFormula (h : Lift X f) (A : D.Dynamics P ε) (ha : 29 ≤ a)
    (law : ShellLaw D (scalingDimension ε) a P.L γ)
    (H : Finset Blk → Sm → ℂ) (r : Blk → Sm → ℂ)
    (hk : ∀ Y, Y.image (parent a P.L) ⊆ X →
      Copy P.L X f (K Y) (H (Y.image (lower P.L f))))
    (hp : ∀ i, parent a P.L i ∈ X → Copy P.L X f (s.p i) (r (lower P.L f i))) :
    s.output γ K X = BMS.finiteStep P.L A.J.M.P (nb (X.image (upper f)))
      s.blockV H r s.blockF s.blockE (X.image (upper f)) := by
  rw [h.finiteStep A ha law (K' := H ∘ image (lower P.L f)) (p := r ∘ lower P.L f) hk hp]
  unfold Slice.onBlocks
  refine finiteStep_local P.odd (upper_level _ _) _ _ _ ?_ ?_
  · intro Y hy
    change H ((project (a*P.L) Y).image (lower P.L f)) = H Y
    exact congrArg H (h.lower_project P.odd hy)
  · intro i hi
    exact congrArg r (h.lower_residue P.odd hi)

/-- The first nonwinding coefficient on any smooth periodic external field.
The extraction is written on ordinary blocks using its periodic data. -/
theorem Lift.first_formula (h : Lift X f) (A : D.Dynamics P ε) (ha : 29 ≤ a)
    (law : ShellLaw D (scalingDimension ε) a P.L γ) {ψ : Sm}
    (hψ : ψ ∈ DCutoff.periodicSet ((a:ℝ)*P.L))
    (g m : ℝ) (F₀ F₁ : Finset (Site a) → Site a → ℂ) :
    let d := scalingDimension ε
    let s := Slice.initial a P.L D d g m ψ F₀ F₁
    let c := D.P d 0 1 0
    let ct := (P.L:ℝ)^(-(2*d))*c
    let p := ordinaryP A.S.rg.hσ g m c ct ψ
    let v := fun i : Blk => Complex.exp
      (-potential Set.univ g m ct (restrictSmooth A.S.rg.σ A.S.rg.hσ {i} ψ))
    s.output γ 0 X = BMS.finiteStep P.L A.J.M.P (nb (X.image (upper f)))
      v 0 p s.blockF s.blockE (X.image (upper f)) := by
  intro d s c ct p v
  have hψ' : ψ ∈ DCutoff.periodicSet (↑(a*P.L):ℝ) := by rwa [Nat.cast_mul]
  have h₀ : 0 < a*P.L := Nat.mul_pos (by omega) P.odd.pos
  have hv : s.blockV = v := funext fun i => bare_potential A.S.rg.hσ h₀ hψ' g m ct i
  rw [← hv]
  exact h.blockFormula A ha law 0 p (fun _ _ => ⟨fun _ _ => rfl,measurable_const⟩)
    (fun i hi => copy_p (by omega) P.odd h hψ A.S.rg.hσ g m c ct i hi)

end
end ConformalPhi4.Volume
