import ConformalQFT.BridgeAgreeRead

/-! Localization of the periodic mark. In the subtraction at the next
layer, the three path identities identify the new unit insertion with
the one formed from that layer's background. -/
namespace ConformalQFT.Lattice.Bridge.Agree
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (Activities Carries Supported At nextRegion regionAt residue)
open Mesh.Quotient (insertNoise source)
open Mesh.Quotient.Ordinary (region_poly)
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6300
set_option Elab.async false
attribute [local instance high] siteEq
attribute [local irreducible] Volume.Slice.output update

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
    (A : D.Dynamics P ε) {a : ℕ} [NeZero a] {B : Finset Blk}

def Placed {a : ℕ} (U : Activities a) (B : Finset Blk) := Carries U B ∧ Supported U

omit [NeZero a] in
lemma combine {U V W : Activities a} (hu : Placed U B) (hv : Placed V B) (hw : Placed W B)
    (α β : ℂ) : Placed ((U - α • V) + β • W) B := by
  constructor
  · intro b hb Y hy
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,hu.1 b hb Y hy,hv.1 b hb Y hy,
      hw.1 b hb Y hy,smul_zero,sub_zero,add_zero]
  intro Y hy
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,hu.2 Y hy,hv.2 Y hy,hw.2 Y hy,
    smul_zero,sub_zero,add_zero]

omit [NeZero a] in
lemma seed_placed (y : A.S.rg.Point) (c : ℝ) {U : Activities a}
    (hu : Supported U) (hd : IsPoly P.L 0 B) (ψ : Sm) : Placed (seed A y c U B ψ) B := by
  constructor
  · intro b hb Y hy
    funext φ
    exact by_contra fun hn => hy (Volume.unit_contains hn (Volume.residue_mem_project a hb))
  intro X hX
  funext φ
  exact by_contra fun hn => hX (Volume.unit_conn (fun _ _ => Volume.adj_symm)
    (Volume.projected_conn P.odd.pos hd) (Volume.support_at hu (φ+ψ)) hn)

variable [NeZero P.L]

lemma forward_placed (J : A.S.rg.Shell) (y : A.S.rg.Point) (γ : Measure Sm)
    {U W : Activities (a*P.L)} (hu : Supported U) (hw : Placed W B) (j : Sm → ℂ) :
    Placed (forward A J y γ U j W) (nextRegion P.L B) := by
  constructor
  · intro b hb
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    intro Y hn
    funext φ
    have hk : At (residue (a*P.L) x) (insertNoise P.L ε φ j W) := by
      intro T ht
      funext ζ
      simp [insertNoise,Volume.inNoise,hw.1 x hx T ht]
    exact Volume.Slice.linear_at _ _ _ hk Y (by rw [← Volume.residue_up]; exact hn)
  intro X hX
  funext φ
  have h₁ : Supported (Volume.inNoise (L := P.L) ε φ U) := by
    intro Y hy
    funext ζ
    simp [Volume.inNoise,hu Y hy]
  have h₂ : Supported (insertNoise P.L ε φ j W) := by
    intro Y hy
    funext ζ
    simp [insertNoise,Volume.inNoise,hw.2 Y hy]
  exact Volume.Slice.linear_supported _ _ (by exact_mod_cast P.L1 : 1 < P.L) h₁ h₂ X hX

variable {J : ℕ → A.S.rg.Shell} {x : ℕ → A.S.rg.Point} {K : ℕ → Family} {i : ℕ}

lemma next_seed (h : Path A J x K (i+1)) (B : Finset Blk) (a : ℕ) [NeZero a] :
    seed A ((J i).flow.f (x i)) ((J i).D.cov.Cp 0)
      (update A (J i) (x i) (law A (J i) a) (K i (a*P.L))) B 0 =
    seed A (x (i+1)) ((J (i+1)).D.cov.C 0) (K (i+1) a) B 0 := by
  obtain ⟨hx,hc,hk⟩ := h.2 i (Nat.lt_succ_self _)
  have h₁ : (J i).D.cov.Cp 0 = (J (i+1)).D.cov.C 0 :=
    congrArg (fun φ : Sm => (φ:E3 → ℝ) 0) hc
  have h₂ : update A (J i) (x i) (law A (J i) a) (K i (a*P.L)) = K (i+1) a :=
    congrArg (fun U : Family => U a) hk
  rw [hx,h₁,h₂]

lemma march_placed (hd : IsPoly P.L 0 B) (j : Sm → ℝ) (ψ : ℕ → Sm)
    (h : Path A J x K i) (ha : 29 ≤ a) :
    Placed (march A J x K B j ψ i a).2 (regionAt P.L B i) := by
  induction i generalizing a with
  | zero =>
    rw [march]
    exact seed_placed A _ _ ((h.1 0 le_rfl).2 a ha).1.2.1 hd _
  | succ i ih =>
    have hprev := prev A h
    have ha' := ha.trans (Nat.le_mul_of_pos_right a P.odd.pos)
    have hs := ((hprev.1 i le_rfl).2 (a*P.L) ha').1.2.1
    have hs' := ((h.1 (i+1) le_rfl).2 a ha).1.2.1
    have hd' := region_poly P.odd hd (i+1)
    rw [Volume.regionAt_succ] at hd'
    rw [march,Volume.regionAt_succ]
    unfold transfer
    dsimp only
    rw [next_seed A h]
    exact combine (forward_placed A _ _ _ hs (ih hprev ha') _)
      (seed_placed A _ _ hs' hd' _)
      (forward_placed A _ _ _ hs (seed_placed A _ _ hs (region_poly P.odd hd i) _) _) _ _

end
end ConformalQFT.Lattice.Bridge.Agree
