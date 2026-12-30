import ConformalPhi4.BMSOrbitMeasurable

/-! 有限候选和的噪声积分换元与实际无穷体积递推。 -/
open Finset MeasureTheory
namespace ConformalPhi4.BMS
open Flow Flow.FC Tiling Layers Classical Step Extraction
noncomputable section

private theorem step_of_pushforward {L : ℕ} (hL : Odd L) {Z : Finset Blk}
    (hZ : ∀ l ∈ Z, l.lev = 1) {Ω : Type*} [MeasurableSpace Ω] (M : Measure Ω)
    (G : Ω → Sm) (hG : Measurable G)
    (v v' : Blk → ℝ) (K : Finset Blk → Sm → ℝ) (K' : Finset Blk → Ω → ℝ)
    (p : Blk → Sm → ℝ) (p' : Blk → Ω → ℝ) (f f' fi fi' : Finset Blk → Blk → ℝ)
    (hv : ∀ x ∈ kids L (nb Z), v x = v' x)
    (hmK : ∀ X, Measurable (K X)) (hmp : ∀ x, Measurable (p x))
    (hK : ∀ X ⊆ kids L (nb Z), ∀ ω, K X (G ω) = K' X ω)
    (hp : ∀ x ∈ kids L (nb Z), ∀ ω, p x (G ω) = p' x ω)
    (hf : ∀ W ∈ SmA L (nb Z), ∀ l ∈ Z, f W l = f' W l)
    (hf' : ∀ W ⊆ Z, ∀ l ∈ Z, f W l = f' W l ∧ fi W l = fi' W l) :
    K₂ (Tch L) (up (L := L)) (kids L (nb Z)) (SmA L (nb Z))
      (fun a : Sm → ℝ => ∫ φ, a φ ∂M.map G) v K p f fi Z =
    K₂ (Tch L) (up (L := L)) (kids L (nb Z)) (SmA L (nb Z))
      (fun a : Ω → ℝ => ∫ ω, a ω ∂M) v' K' p' f' fi' Z := by
  apply AgreeF.K₂_eq (v'' := 0) (v''' := 0) (cst := 0) (cst' := 0)
  have ha := nb_lev hZ
  refine ⟨agree_nb hL (i := 0) ha ha (self_nb _) (self_nb _), fun x hx _ => hv x hx,
    ?_, fun W hw l hl => (hf' W hw l hl).1, fun W hw l hl => (hf' W hw l hl).2,
    ?_, fun _ _ => rfl, fun _ _ => rfl⟩
  · intro Y Q hY hQ
    have hm : Measurable fun φ => (∏ X ∈ Y, K X φ) * ∏ x ∈ Q, p x φ :=
      (Y.measurable_fun_prod fun X _ => hmK X).mul (Q.measurable_fun_prod fun x _ => hmp x)
    simp only [Finset.prod_apply, Pi.mul_apply]
    rw [integral_map hG.aemeasurable hm.aestronglyMeasurable]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun ω => ?_
    exact congrArg₂ (· * ·)
      (prod_congr rfl fun X hx => hK X (fun _ h => (hY X hx _ h).1) ω)
      (prod_congr rfl fun x hx => hp x (hQ x hx).1 ω)
  · intro l hl
    unfold newW vL Extraction.wt
    exact congrArg₂ (· * ·)
      (prod_congr rfl fun x hx => hv x (mem_filter.mp hx).1)
      (prod_congr rfl fun W hw => hf W (mem_filter.mp hw).1 l hl)

namespace Orbit
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ} (O : Orbit P e)

set_option maxHeartbeats 1500000 in
theorem next_lift (i : ℕ) {Z : Finset Blk} (hZ : IsPoly P.L 1 Z) (φ : Sm) :
    O.bulk.next i (nb (liftX i Z)) O.bulk.K (liftX i Z) φ =
      FSp.Kn O.coord (O.law i) id (O.realState i) (O.D i) Z (O.scale i φ) := by
  let Λ := kids P.L (nb Z)
  let S := (liftX i Λ).biUnion (O.noise i).nr
  have ha := nb_lev hZ.2
  have hl (x : Blk) (hx : x ∈ Λ) : x.lev = 0 := by
    have h := ha _ ((mem_kids P.odd (i := 0) ha).mp hx)
    change x.lev + 1 = 1 at h
    omega
  have hs (x : Blk) (hx : x ∈ Λ) : (O.noise i).nr (liftB i x) ⊆ S :=
    subset_biUnion_of_mem _ (mem_image_of_mem _ hx)
  have hsum := prod_congr (rfl : Z = Z) (fun l h =>
    congrArg Real.exp (O.E0_lift i (hZ.2 l h)))
  have he (W : Finset Blk) (hw : ∀ x ∈ W, x.lev = 1) (l : Blk) (hl : l ∈ Z) :=
    O.fn_lift i hw (hZ.2 _ hl) φ
  rw [Bulk.next,nb_map,kids_map i _ ha,smA_map P.odd.pos,step_map P.odd.pos,
    prod_image (inj i).injOn,hsum,FSp.Kn,nextK,O.law_eq]
  refine congrArg₂ (· * ·) rfl ?_
  symm
  apply step_of_pushforward P.odd hZ.2 (O.noise i).P (O.full i) (O.full_meas i)
  · intro x hx
    change Real.exp (-O.fineT i x (O.scale i φ)) =
      if liftB i x ∈ liftX i Λ then Real.exp (-O.Vt (liftB i x) φ) else _
    rw [if_pos (mem_image_of_mem _ hx),O.Vt_lift i (hl x hx)]
  · intro X
    have h := (O.measurable_K i X).comp (measurable_id.add_const (O.scale i φ))
    rw [O.k_eq] at h
    exact h
  · intro x
    exact O.measurable_P i x (O.scale i φ)
  · intro X hX ω
    have h := O.full_K i ω S (X := X) (fun x hx => hl x (hX hx)) (fun x hx => hs x (hX hx)) φ
    rw [O.k_eq] at h
    exact h
  · intro x hx ω
    change Pfun (O.fineV i) (O.fineT i) (O.full i ω) x (O.scale i φ) =
      if liftB i x ∈ liftX i Λ then Pfun O.V O.Vt ((O.noise i).fs S ω) (liftB i x) φ else 0
    rw [if_pos (mem_image_of_mem _ hx)]
    exact O.full_P i ω S (hl _ hx) (hs _ hx) φ
  · intro W hw l h
    rw [← O.law_eq]
    exact congrArg Real.exp (he W (fun x hx => ha _ ((mem_SmA.mp hw).1 hx)) l h).symm
  · intro W hw l h
    rw [← O.law_eq]
    have h₁ := he W (fun x hx => hZ.2 _ (hw hx)) l h
    exact ⟨congrArg Real.exp h₁.symm, congrArg (fun t => Real.exp (-t)) h₁.symm⟩

theorem isFlow : O.bulk.IsFlow := by
  refine ⟨O.K_zero,?_⟩
  intro i Z hZ
  have h : IsPoly P.L 1 (Z.image (blockAtLayer 1)) := isPoly_blockAtLayer P.odd.pos hZ
  have he : liftX i (Z.image (blockAtLayer 1)) = Z := by
    unfold liftX
    rw [image_image]
    have hh : Z.image (liftB i ∘ blockAtLayer 1) = Z.image id :=
      image_congr fun x hx => Blk.ext (hZ.2 _ hx).symm rfl
    rw [hh,image_id]
  funext φ
  have H := (O.K_succ_lift i h φ).trans (O.next_lift i h φ).symm
  rw [he] at H
  exact H

end Orbit
end
end ConformalPhi4.BMS
