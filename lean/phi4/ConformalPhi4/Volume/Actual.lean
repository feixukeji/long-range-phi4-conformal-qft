import ConformalPhi4.Volume.PeriodExtract
import ConformalPhi4.Volume.Support

/-! The fixed extraction on the quotient, and the actual torus slice. -/
open Finset MeasureTheory
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical

variable {a : ℕ} [NeZero a] {W : Finset Blk} {l : Blk} {φ : Sm}
  {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε g m : ℝ}
  {A : D.Dynamics P ε}

def pinnedExtract (F : Finset Blk → Blk → ℂ) (Y : Finset (Site a)) (i : Site a) :=
  F (lifted 1 (rep i) Y) (block 1 (rep i))

theorem pinnedExtract_eq (ha : 29 ≤ a) {L : ℕ} (hL : 1 ≤ L) (hl : l.lev = 1)
    (hw : W ∈ sm L l) {F : Finset Blk → Blk → ℂ}
    (hF : ∀ t, reduce a t = 0 → F (W.image (translateBlock t)) (translateBlock t l) = F W l) :
    pinnedExtract F (project a W) (residue a l) = F W l := by
  let i := residue a l
  let t := rep i - l.pos
  have ht : reduce a t = 0 := by
    rw [show reduce a t = reduce a (rep i) - i by funext j; exact Int.cast_sub _ _,reduce_rep,sub_self]
  have he : translateBlock t l = block 1 (rep i) :=
    Blk.ext hl (show l.pos + (rep i - l.pos) = rep i by abel)
  have hm := mem_image_of_mem (fun Y : Finset Blk => Y.image (translateBlock t)) hw
  rw [sm_translate hL,he] at hm
  have hmem : reduce a (rep i) ∈ project a W := by
    rw [reduce_rep]
    exact mem_image_of_mem _ ((mem_sm_iff hL).mp hw).2.2
  have hs : (project a W).card < a := lt_of_le_of_lt
    (card_image_le.trans ((mem_sm_iff hL).mp hw).2.1) (by omega)
  obtain ⟨hk,_,hr⟩ := rooted_spec hmem hs
  have hy : lifted 1 (rep i) (project a W) ∈ sm L (block 1 (rep i)) := by
    obtain ⟨hp,hn,_⟩ := (mem_sm_iff hL).mp hw
    exact (mem_sm_iff hL).mpr ⟨hk.polymer (projected_conn hL hp) hL 1,
      (lifted_card hmem hs 1).trans_le (card_image_le.trans hn),
      mem_image.mpr ⟨_,hmem,congrArg (block 1) hr⟩⟩
  have hy' : lifted 1 (rep i) (project a W) = W.image (translateBlock t) := by
    apply project_inj_small ha hL _ hy hm
    rw [project_lifted hmem hs]
    unfold project
    rw [image_image]
    refine image_congr fun x _ => ?_
    change reduce a x.pos = reduce a (x.pos + t)
    rw [show reduce a (x.pos + t) = reduce a x.pos + reduce a t by
      funext j; exact Int.cast_add _ _,ht,add_zero]
  unfold pinnedExtract
  change F (lifted 1 (rep i) (project a W)) (block 1 (rep i)) = _
  rw [hy',← he,hF t ht]

def down (L : ℕ) (ε : ℝ) (φ : Sm) :=
  scl ((L:ℝ)^(-scalingDimension ε)) ((L:ℝ)⁻¹) φ

omit [NeZero a] in
lemma down_periodic {L : ℕ} (hL : 0 < L) (hp : φ ∈ periodicSet a) (e : ℝ) :
    down L e φ ∈ periodicSet ((a:ℝ)*L) := by
  intro x z
  have he : (L:ℝ)⁻¹ • (x + shift ((a:ℝ)*L) z) =
      (L:ℝ)⁻¹ • x + shift a z := by
    have h : (L:ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    ext i
    change (L:ℝ)⁻¹ * (x i + (a:ℝ)*L*(z i:ℝ)) = (L:ℝ)⁻¹*x i + a * (z i:ℝ)
    field_simp
  exact congrArg (((L:ℝ)^(-scalingDimension e)) * ·)
    ((congrArg (eval φ) he).trans (hp _ z))

def quartic (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) := A.S.rg.gbar + (A.path g m n).1
def massTerm (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) := (A.path g m n).2.1

lemma quartic_eq (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) :
    (quartic A g m n : ℂ) = (A.input g m n).g := Complex.ofReal_add _ _
lemma massTerm_eq (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) :
    (massTerm A g m n : ℂ) = (A.input g m n).m := rfl

theorem quartic_pos (h : A.Critical g m) (n : ℕ) : 0 < quartic A g m n := by
  unfold quartic
  linarith [A.budget.box.quartic,A.S.rg.gp,(abs_le.mp (h.2.1 n)).1]

def localZero (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) :=
  stepF₀ P.L ε A.J.D.cov A.J.M.P (A.input g m n)

def localField (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (φ : Sm) (W : Finset Blk) (l : Blk) :=
  stepF₁ P.L ε A.J.D.cov A.J.M.P (A.input g m n) W l
    (restrictSmooth A.S.rg.σ A.S.rg.hσ {l} φ)

def actual (a : ℕ) (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (φ : Sm) :=
  Slice.initial a P.L D (scalingDimension ε) (quartic A g m n) (massTerm A g m n)
    (down P.L ε φ) (pinnedExtract (localZero A g m n)) (pinnedExtract (localField A g m n φ))

variable (ha : 29 ≤ a) (h : A.Critical g m) (n : ℕ)
include ha h

theorem actual_zero (φ : Sm) (hl : l.lev = 1) (hw : W ∈ sm P.L l) :
    (actual a A g m n φ).F₀ (project a W) (residue a l) = localZero A g m n W l :=
  pinnedExtract_eq ha P.odd.pos hl hw (fun t _ => translate_F₀ (M := A.J.M) P.odd (h.adm n) t W l)

theorem actual_field (hp : φ ∈ periodicSet a) (hl : l.lev = 1) (hw : W ∈ sm P.L l) :
    (actual a A g m n φ).F₁ (project a W) (residue a l) = localField A g m n φ W l := by
  refine pinnedExtract_eq (F := localField A g m n φ) ha P.odd.pos hl hw ?_
  intro t ht
  have he := translate_F₁ (M := A.J.M) P.odd (h.adm n) t W l φ
  rw [offset_periodic hp ht] at he
  exact he

theorem actual_vacuum (φ : Sm) (hl : l.lev = 1) :
    (actual a A g m n φ).blockE l = ∑ W ∈ sm P.L l, localZero A g m n W l :=
  sum_congr rfl fun _ hw => actual_zero ha h n φ hl hw

theorem actual_extract (hp : φ ∈ periodicSet a) (hl : l.lev = 1) (hw : W ∈ sm P.L l) :
    (actual a A g m n φ).blockF W l = localZero A g m n W l + localField A g m n φ W l :=
  congrArg₂ (· + ·) (actual_zero ha h n φ hl hw) (actual_field ha h n hp hl hw)

omit ha h in
theorem actual_local [NeZero P.L] (A : D.Dynamics P ε) (g m : ℝ) (φ : Sm) (i : Site (a*P.L)) :
    (actual a A g m n φ).p i ∈ localRing P.L {parent a P.L i} :=
  Slice.initial_local P.odd i

omit ha in
theorem actual_bounded [NeZero P.L] (φ : Sm) (γ : Measure Sm) (i : Site (a*P.L)) :
    MemLp ((actual a A g m n φ).p i) ⊤ γ :=
  Slice.initial_bounded P.odd (quartic_pos h n) i

end
end ConformalPhi4.Volume
