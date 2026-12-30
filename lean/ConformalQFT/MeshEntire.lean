import ConformalQFT.MeshLift
import ConformalPhi4.BMS.EntirePath

/-! Entire dependence of the mesh step on its auxiliary parameter, including
the real field derivatives. Interpolation uses the actual mesh polynomials;
the activity representatives are needed only at the interpolation nodes. -/

namespace ConformalQFT.Lattice.Mesh.Contour

open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical BMS.Order.Interpolation
open Joint Reblock Polymer
open private BMS.Order.Interpolation.extract_entire from ConformalPhi4.BMS.EntirePath

noncomputable section

variable {n M L σ : ℕ} {hσ : 2 ≤ σ} {Z : Finset Blk} {S : Finset Label}
    {h κ α d ct : ℝ} {C : Site → ℝ} {μ : Measure Sm} {u : Input σ hσ}

private def factorsAt (M L : ℕ) (C : Site → ℝ) (ct : ℝ) (u : Input σ hσ) (z : ℂ) :
    ∀ i : Label, Joint.Kernel σ hσ (site i)
  | .inl X => doubleActivity M L C ct u z X
  | .inr _ => Mesh.single M u.g u.m (C 0) ct z

private def onOccupied (M L : ℕ) (C : Site → ℝ) (ct : ℝ) (u : Input σ hσ)
    (S : Finset Label) (z : ℂ) (ζ : Sm) :=
  pieces (factorsAt M L C ct u z) S (restrictSmooth σ hσ (occ S) ζ)

private lemma occupied_degree (S : Finset Label) (ζ : Sm) (ψ : BMS.Field σ hσ (occ S)) :
    BMS.Order.Interpolation.Grid.Degree (S.card * 3) (fun z => onOccupied M L C ct u S z ζ ψ) := by
  refine BMS.Order.Interpolation.Grid.prod S (fun i z =>
    piece (factorsAt M L C ct u z) i (restrictSmooth σ hσ (occ S) ζ) ψ) fun i hi => ?_
  simp only [piece, dif_pos (subset_site hi)]
  cases i with
  | inl X =>
    simp only [factorsAt, doubleActivity]
    simpa only [mul_zero, zero_add] using BMS.Order.Interpolation.Grid.cubic 0 _ _
  | inr x => exact BMS.Order.Interpolation.Grid.cubic ..

variable (ho : Odd L) (hs : 4 ≤ σ) (hh : 0 < h) (hk : 0 < κ)
    (hi : ∀ Y : Finset Blk, (∀ x ∈ Y, x.lev = 0) →
      Integrable (fun ζ => fluctReg (3*κ) α (restrictSmooth σ hσ Y ζ)) μ)
    (had : ∀ z : ℂ, ∃ U : ∀ X, BMS.Order.DoubleActivity n σ hσ X,
      ∃ P : ∀ l : Blk, BMS.Order.DoubleActivity n σ hσ {l},
        Represents M L C ct u z U P ∧ BMS.Order.Fluct.Admissible L h κ α U P)

include ho hs hh hk hi had in
private lemma occupied_entire (hc : Ok (Tch L) S) (hy : ∀ x ∈ occ S, x.lev = 0) :
    EntireJet n (fun z ψ => ∫ ζ, onOccupied M L C ct u S z ζ ψ ∂μ) := by
  refine BMS.Order.Interpolation.Grid.integral (by norm_num : (0:ℝ) < 1)
    (occupied_degree S) ?_
  intro z _
  obtain ⟨U, P, hrep, ha⟩ := had z
  have he : BMS.Order.Fluct.data U P = factorsAt M L C ct u z := by
    funext i ζ
    cases i with
    | inl X => exact hrep.1 X ζ
    | inr l => exact hrep.2 l ζ
  have heq : onOccupied M L C ct u S z = BMS.Order.Fluct.sample U P S := by
    unfold onOccupied BMS.Order.Fluct.sample
    rw [he]
  have hw := BMS.Order.Fluct.weak_sample ho hc hs hh hk ha hy (hi _ hy)
  rw [heq]
  refine ⟨fun ψ => ?_, hw.contDiff⟩
  simpa only [iteratedFDeriv_zero_apply] using hw.int_eval (Nat.zero_le n) ψ Fin.elim0

private def familyIntegral (M : ℕ) (ho : Odd L) (d : ℝ) (C : Site → ℝ) (ct : ℝ)
    (μ : Measure Sm) (u : Input σ hσ) (S : Finset Label) (z : ℂ) (φ : BMS.Field σ hσ Z) :=
  ∫ ζ, (∏ X ∈ S.toLeft, Mesh.Step.factorK M ho d C ct u φ z X ζ) *
    (∏ l ∈ S.toRight, Mesh.Step.factorP M ho d u.g u.m (C 0) ct φ z l ζ) ∂μ

include ho hs hh hk hi had in
private lemma family_entire (d : ℝ) (hz : IsPoly L 1 Z) (hc : Ok (Tch L) S) :
    EntireJet n (familyIntegral (Z := Z) M ho d C ct μ u S) := by
  by_cases hu : ∀ x ∈ occ S, up (L := L) x ∈ Z
  swap
  · suffices familyIntegral (Z := Z) M ho d C ct μ u S = fun _ _ => (0:ℂ) by
      rw [this]
      exact EntireJet.fixed contDiff_const
    push Not at hu
    obtain ⟨x, hx, hnot⟩ := hu
    funext z φ
    unfold familyIntegral
    refine integral_eq_zero_of_ae (ae_of_all _ fun ζ => ?_)
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨X, hX, hmem⟩ := mem_U.mp hx
      exact mul_eq_zero.mpr (Or.inl (Finset.prod_eq_zero hX (dif_neg fun h => hnot (h _ hmem))))
    · exact mul_eq_zero.mpr (Or.inr (Finset.prod_eq_zero hx (dif_neg hnot)))
  have hy (x) (hx : x ∈ occ S) : x.lev = 0 := Nat.succ.inj (hz.2 _ (hu x hx))
  let T : BMS.Field σ hσ Z →L[ℝ] BMS.Field σ hσ (occ S) :=
    ⟨shrinkField ho d hu, continuous_shrinkField ho hu d⟩
  have hprod (z : ℂ) (φ : BMS.Field σ hσ Z) (ζ : Sm) :
      (∏ X ∈ S.toLeft, Mesh.Step.factorK M ho d C ct u φ z X ζ) *
        (∏ l ∈ S.toRight, Mesh.Step.factorP M ho d u.g u.m (C 0) ct φ z l ζ) =
          onOccupied M L C ct u S z ζ (T φ) := by
    unfold onOccupied pieces
    conv_rhs => arg 1; rw [← Finset.toLeft_disjSum_toRight (u := S)]
    rw [Finset.prod_disjSum]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun X hX => ?_)
      (Finset.prod_congr rfl fun l hl => ?_)
    · have hsub : site (.inl X) ⊆ occ S := subset_site (Finset.mem_toLeft.mp hX)
      have hparent : ∀ x ∈ X, up (L := L) x ∈ Z := fun x h => hu x (hsub h)
      rw [piece, dif_pos hsub, Mesh.Step.factorK, dif_pos hparent]
      rfl
    · have hsub : site (.inr l) ⊆ occ S := subset_site (Finset.mem_toRight.mp hl)
      rw [piece, dif_pos hsub, Mesh.Step.factorP, dif_pos (hu l (Finset.mem_union_right _ hl))]
      rfl
  unfold familyIntegral
  simp_rw [hprod]
  exact (occupied_entire ho hs hh hk hi had hc hy).pull T

include ho hs in
private lemma omitted_smooth (hM : Odd M) (hd : 0 ≤ d) (n : ℕ) (g m : ℂ) (ct : ℝ) (x : Blk) :
    ContDiff ℝ n (fun φ : BMS.Field σ hσ Z => Mesh.Step.omitted M ho d g m ct φ x) := by
  by_cases hx : up (L := L) x ∈ Z
  · simp only [Mesh.Step.omitted, dif_pos hx, Mesh.Step.pull]
    exact ((Mesh.potential_reg n hM hs ∅ g m ct).neg.exp.shrink ho hd _).smooth
  · simp only [Mesh.Step.omitted, dif_neg hx]
    exact contDiff_const

include ho hs hh hk hi had in
private lemma fluctuation_entire (hM : Odd M) (hd : 0 ≤ d) (hz : IsPoly L 1 Z) (Y : Finset Blk) :
    EntireJet n (fun z (φ : BMS.Field σ hσ Z) => fluctStep L μ (kids L (nb Z))
      (Mesh.Step.omitted M ho d u.g u.m ct φ) (Mesh.Step.factorK M ho d C ct u φ z)
      (Mesh.Step.factorP M ho d u.g u.m (C 0) ct φ z) Y) := by
  unfold fluctStep 𝒮 Extraction.act
  refine EntireJet.sum _ fun S _ => ?_
  by_cases hc : Ok (Tch L) S
  · simp only [wgt, if_pos hc, Pi.mul_apply, Finset.prod_apply, Extraction.wt]
    refine (family_entire ho hs hh hk hi had d hz hc).mul ?_
    exact EntireJet.prod _ fun x _ =>
      EntireJet.fixed (omitted_smooth ho hs hM hd n u.g u.m ct x)
  · simp only [wgt, if_neg hc]
    exact EntireJet.fixed contDiff_const

end

set_option maxHeartbeats 1200000 in
theorem path_entire {n L σ : ℕ} {hσ : 2 ≤ σ} {Z : Finset Blk} (F : ℝ → ℝ) (s : ℝ)
    (ho : Odd L) (k : ℕ) (μ : Measure Sm) (u : Input σ hσ) (hs : 4 ≤ σ)
    (hd : 0 ≤ (3-2*s)/2) {h κ α : ℝ} (hh : 0 < h) (hk : 0 < κ)
    (hi : ∀ Y : Finset Blk, (∀ x ∈ Y, x.lev = 0) →
      Integrable (fun ζ => fluctReg (3*κ) α (restrictSmooth σ hσ Y ζ)) μ)
    (hz : IsPoly L 1 Z) :
    let d := (3-2*s)/2
    let C := Shell.covariance F s d L k
    let ct := (L:ℝ)^(-(2*d)) * Shell.covariance F s d L (k+1) 0
    (∀ z : ℂ, ∃ U : ∀ X, BMS.Order.DoubleActivity n σ hσ X,
      ∃ P : ∀ l : Blk, BMS.Order.DoubleActivity n σ hσ {l},
      Represents (L^k) L C ct u z U P ∧ BMS.Order.Fluct.Admissible L h κ α U P) →
      EntireJet n (fun z => Mesh.Step.path F s ho k μ u z Z) := by
  intro d C ct had
  let M := L^k
  have hM : Odd M := ho.pow
  let c := Shell.covariance F s d L (k+1) 0
  let a := probes u μ ct
  let v := added F s L k
  let g := scalePower L d 4 * u.g
  let Λ := kids L (nb Z)
  let base := fun l (φ : BMS.Field σ hσ Z) =>
    blockedWeight L Λ (Mesh.Step.omitted M ho d u.g u.m ct φ) l
  let avg := fun Y z (φ : BMS.Field σ hσ Z) => fluctStep L μ Λ
    (Mesh.Step.omitted M ho d u.g u.m ct φ) (Mesh.Step.factorK M ho d C ct u φ z)
    (Mesh.Step.factorP M ho d u.g u.m (C 0) ct φ z) Y
  let f := fun W l z (φ : BMS.Field σ hσ Z) => Mesh.Step.counter M L d c v g a φ z W l
  let e := Mesh.Step.vacuum M L d c v g a
  have heq : (fun z => Mesh.Step.path F s ho k μ u z Z) =
      fun z (φ : BMS.Field σ hσ Z) => extractStep L (nb Z) (fun l => base l φ)
        (fun Y => avg Y z φ) (fun W l => f W l z φ) (e z) Z := by
    funext z φ
    simp only [Mesh.Step.path, if_pos hz, finiteStep, image_kids ho (i := 0) (nb_lev hz.2),
      extractStep]
    rfl
  rw [heq]
  refine BMS.Order.Interpolation.extract_entire n L (nb Z) base avg f e ?_ ?_ ?_
    (fluctuation_entire ho hs hh hk hi had hM hd hz)
  · intro l
    unfold base blockedWeight Extraction.wt
    exact BMS.Order.Fluct.smooth_prod _ _ fun x _ => omitted_smooth ho hs hM hd n u.g u.m ct x
  · intro W l
    by_cases hl : l ∈ Z
    · simp only [f, Mesh.Step.counter, dif_pos hl]
      have hQ := (Mesh.extractQ_reg (hσ := hσ) n (hM.mul ho) hs v g c W).restrict
        (Finset.singleton_subset_iff.mpr hl)
      have hR := (Mesh.extractR_reg (hσ := hσ) n hM ho hs d W a).restrict
        (Finset.singleton_subset_iff.mpr hl)
      exact ((EntireJet.scalar (a := fun z => z^2) (by fun_prop)).mul
        (EntireJet.fixed hQ.smooth)).add
          ((EntireJet.scalar (a := fun z => z^3) (by fun_prop)).mul (EntireJet.fixed hR.smooth))
    · simp only [f, Mesh.Step.counter, dif_neg hl]
      exact EntireJet.fixed contDiff_const
  · intro l
    unfold e Mesh.Step.vacuum
    fun_prop

end ConformalQFT.Lattice.Mesh.Contour
