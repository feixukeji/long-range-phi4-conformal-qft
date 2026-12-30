import ConformalQFT.TwistAgreeBasic

/-! Reading the ordinary recursion from smooth restrictions on a finite
set. The parameters at the previous step are the original parameter
and the new shell, with the product measurable space. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Ordinary
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (OnBlocks Level block down nextRegion regionAt)
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 6000
set_option Elab.async false
attribute [local irreducible] System.run meshPotential Shell.covariance Shell.fluctuation
  BMS.finiteStep

variable {β : Type} [MeasurableSpace β] {u : β → Sm} {X D Z : Finset Blk}
    {S : System} {g m : ℝ} {L : ℕ} {W : Mark}

private lemma step_local (ho : Odd L) (hz : ∀ z ∈ Z, z.lev = 1)
    (γ : Measure Sm) [IsFiniteMeasure γ] (E : Blk → ℂ)
    {v : β → Blk → ℂ} {K : β → Finset Blk → Sm → ℂ} {p : β → Blk → Sm → ℂ}
    {F : β → Finset Blk → Blk → ℂ}
    (hv : ∀ i, up (L := L) i ∈ Z → Measurable fun t => v t i)
    (hk : ∀ Y, (∀ i ∈ Y, up (L := L) i ∈ Z) → Measurable fun t : β × Sm => K t.1 Y t.2)
    (hp : ∀ i, up (L := L) i ∈ Z → Measurable fun t : β × Sm => p t.1 i t.2)
    (hf : ∀ i ∈ Z, ∀ U, Measurable fun t => F t U i) :
    Measurable fun t => BMS.finiteStep L γ (nb Z) (v t) (K t) (p t) (F t) E Z := by
  let v' := fun t i => if up (L := L) i ∈ Z then v t i else 0
  let K' := fun t Y => if ∀ i ∈ Y, up (L := L) i ∈ Z then K t Y else 0
  let p' := fun t i => if up (L := L) i ∈ Z then p t i else 0
  have he (t : β) : BMS.finiteStep L γ (nb Z) (v t) (K t) (p t) (F t) E Z =
      BMS.finiteStep L γ (nb Z) (v' t) (K' t) (p' t) (F t) E Z :=
    Volume.finiteStep_congr ho hz (fun _ hi => (if_pos hi).symm)
      (fun _ hy => (if_pos hy).symm) (fun _ hi => (if_pos hi).symm)
      (fun _ _ _ _ => rfl) (fun _ _ => rfl)
  simp_rw [he]
  refine Volume.readable_step L γ (nb Z) E Z ?_ ?_ ?_ hf
  · intro i
    by_cases hi : up (L := L) i ∈ Z
    · simp only [v',if_pos hi]; exact hv i hi
    simp only [v',if_neg hi]; exact measurable_const
  · intro Y
    by_cases hy : ∀ i ∈ Y, up (L := L) i ∈ Z
    · simp only [K',if_pos hy]; exact hk Y hy
    simp only [K',if_neg hy]; exact measurable_const
  intro i
  by_cases hi : up (L := L) i ∈ Z
  · simp only [p',if_pos hi]; exact hp i hi
  simp only [p',if_neg hi]; exact measurable_const

def raised (X : Finset Blk) := X.image (blockAtLayer 1)

lemma raised_lev (X : Finset Blk) : ∀ z ∈ raised X, z.lev = 1 := by
  intro z hz
  obtain ⟨_,_,rfl⟩ := mem_image.mp hz
  rfl

lemma kid_level (L : ℕ) (hz : ∀ z ∈ Z, z.lev = 1)
    (hy : ∀ x ∈ X, up (L := L) x ∈ Z) : Level X := by
  intro x hx
  exact Nat.succ.inj (hz _ (hy x hx))

lemma on_plus {v : β → Sm} (hv : OnBlocks X v) :
    OnBlocks X (fun t : β × Sm => v t.1 + t.2) := by
  intro l hl y hy
  exact ((hv l hl y hy).comp measurable_fst).add
    ((Volume.eval_meas (DCutoff.euclid y)).comp measurable_snd)

lemma read_corner (h : S.Tuned g m) (k : ℕ) [IsFiniteMeasure (S.P k)]
    {j : Sm → ℂ} (hj : Measurable j) (hw : Reads W) (hu : OnBlocks X u) :
    Measurable fun t => corner S.L S.ε (layer S g m k) j W X (u t) := by
  have hv : OnBlocks (raised X) u := by
    intro z hz
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hz
    exact hu l hl
  let η (t : β) := down S.L S.ε (u t)
  let A := layer S g m k
  let v := fun t => A.tilde (η t)
  let J := fun t Y ζ => A.K Y (η t+ζ) + j ζ * W Y (η t+ζ)
  let p := fun t i ζ => A.V (η t+ζ) i - A.tilde (η t) i
  have ho : Odd (depth S k) := S.odd.pow
  refine step_local (Z := raised X) S.odd (raised_lev X) (S.P k) A.E (v := v)
    (K := J) (p := p) (F := fun t => A.F (u t)) ?_ ?_ ?_ ?_
  · intro i hi
    have hi' := hv.fine S.odd S.ε (Y := {i}) (by simpa using hi)
    exact read_weight hi' (mem_singleton_self i) ho _ _ _
  · intro Y hy
    have hY := on_plus (hv.fine S.odd S.ε hy)
    exact (read_bulk h k hY).add ((hj.comp measurable_snd).mul
      (hw _ _ Y (kid_level S.L (raised_lev X) hy) hY))
  · intro i hi
    have hi' := hv.fine S.odd S.ε (Y := {i}) (by simpa using hi)
    exact (read_weight (on_plus hi') (mem_singleton_self i) ho _ _ _).sub
      ((read_weight hi' (mem_singleton_self i) ho _ _ _).comp measurable_fst)
  exact fun _ hi U => read_counter S g m k hv hi U

lemma read_apply (h : S.Tuned g m) (k : ℕ) [IsFiniteMeasure (S.P k)]
    (D : Finset Blk) {j : Sm → ℂ} (hj : Measurable j) (hw : Reads W) :
    Reads (applyMark S.L S.ε (layer S g m k) D j W) := by
  intro β _ u X _ hu
  by_cases hx : IsPoly S.L 0 X ∧ nextRegion S.L D ⊆ X
  · simp only [applyMark,if_pos hx]
    exact (read_corner h k hj hw hu).sub (read_corner h k (j := 0) measurable_const
      (W := 0) (fun _ _ _ _ _ _ => measurable_const) hu)
  simp only [applyMark,if_neg hx]; exact measurable_const

lemma read_run (h : S.Tuned g m) (hP : ∀ k, IsFiniteMeasure (S.P k)) (k : ℕ)
    {j : Sm → ℝ} {M : ℝ} (hj : Atomic D j M) (H : Sm) (i : ℕ) :
    Reads (meshRun S g m k D j H i).2 := by
  unfold meshRun
  induction i with
  | zero =>
    rw [run]
    exact read_initial h _ _ _
  | succ i ih =>
    have := hP (k+i)
    have ht := hj.iterate S.odd S.ε i
    have h₁ := read_apply h (k+i) (regionAt S.L D i) ht.exponent_meas ih
    have h₂ := read_initial h (k+(i+1)) (nextRegion S.L (regionAt S.L D i)) 0
    have h₃ := read_apply h (k+i) (regionAt S.L D i) ht.error_meas
      (read_initial h (k+i) (regionAt S.L D i) 0)
    rw [run]
    intro β _ u X hx hu
    exact ((h₁ β u X hx hu).sub (measurable_const.mul (h₂ β u X hx hu))).add
      (measurable_const.mul (h₃ β u X hx hu))

-- The API includes the polymer hypothesis for the anchor; `read_run`
-- establishes measurability even for an arbitrary finite anchor.
set_option linter.unusedVariables false in
theorem readable {K F : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hn : (∫ t in Set.Ioi (0:ℝ), t * F t ^ 2) = 1) {L : ℕ} (ho : Odd L)
    {ε : ℝ} (he : ε ∈ Set.Ioc (0:ℝ) (1/5)) (κ c : ℝ) (D : Finset Blk)
    (hd : IsPoly L 0 D) (i : ℕ) {j : Sm → ℝ} {M : ℝ} (hj : Atomic D j M) (H : Sm) :
    let S := actual hs hn ho he κ c
    ∀ g m, S.Tuned g m → ∀ k : ℕ, ∀ (β : Type) [MeasurableSpace β] (u : β → Sm)
      (X : Finset Blk), (∀ x ∈ X, x.lev = 0) → OnBlocks X u →
      Measurable fun t => (meshRun S g m k D j H i).2 X (u t) := by
  intro S g m h k
  have hP (r : ℕ) : IsFiniteMeasure (S.P r) := by unfold S actual; dsimp; infer_instance
  exact read_run h hP k hj H i

end
end ConformalQFT.Lattice.Mesh.Quotient.Ordinary
