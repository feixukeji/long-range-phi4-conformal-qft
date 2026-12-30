import ConformalQFT.RadialGapEven

/-! A simultaneous reflection of the source and the two marked factors
commutes with every step of the expansion, including collisions. -/
namespace ConformalQFT.Radial.Mark
open MeasureTheory Filter Topology ConformalPhi4 Finset
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Dynamics FSp
open BMS.Mirror Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε g m : ℝ} {A : D.Dynamics P ε} {i : Fin 3} {j j' : Flow.E3 → ℝ}
    {σ : ℕ} {hσ : 2 ≤ σ}

def SourcePair (i : Fin 3) (j j' : Flow.E3 → ℝ) : Prop :=
  ∀ x, j' (reflectE i x) = j x

lemma SourcePair.iterate (h : SourcePair i j j') (L : ℕ) (δ : ℝ) (k : ℕ) :
    SourcePair i (sourceAt L δ j k) (sourceAt L δ j' k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro x
    rw [sourceAt_succ, sourceAt_succ, nextSource, nextSource, ← Mirror.smul, ih]

lemma SourcePair.weight (h : SourcePair i j j') (A : D.Dynamics P ε) (ζ : Sm) :
    Volume.weight A j' (reflectSmooth i ζ) = Volume.weight A j ζ := by
  have ht (u) : reflectSmooth i (reflectSmooth i u) = u := by ext x; simp
  have hm := A.J.M.measurePreserving_reflectSmooth i
  let E : Sm ≃ᵐ Sm := ⟨⟨reflectSmooth i,reflectSmooth i,ht,ht⟩,hm.measurable,hm.measurable⟩
  have hx : FluctuationLaw.smearSource j' ∘ E = FluctuationLaw.smearSource j := by
    funext u
    unfold Function.comp FluctuationLaw.smearSource
    have he (f : Flow.E3 → ℝ) : (∫ x, f x) = ∫ x, f (reflectE i x) := by
      nth_rw 1 [← (preserves i).map_eq]
      exact integral_map_equiv (Mirror.equiv i) _
    rw [he]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change j' (reflectE i x) * (u : Flow.E3 → ℝ) (reflectE i (reflectE i x)) = j x * _
    rw [h, Mirror.invol]
  have hv := ProbabilityTheory.variance_map_equiv (μ := A.J.M.P) (FluctuationLaw.smearSource j') E
  rw [hx, show A.J.M.P.map E = A.J.M.P from hm.map_eq] at hv
  unfold Volume.weight Source.factor
  rw [hv, show FluctuationLaw.smearSource j' (reflectSmooth i ζ) = _ from congrFun hx ζ]

def Matches (i : Fin 3) (u v : RemainderData σ hσ) : Prop :=
  ∀ X φ ψ, Rel i φ ψ → v (Mirror.mirror i X) ψ = u X φ

namespace Matches
variable {u v w z : RemainderData σ hσ}

lemma relabel (h : Matches i u v) (L : ℕ) :
    Matches i (relabelRemainder L 0 1 u) (relabelRemainder L 0 1 v) := by
  intro X φ ψ hr
  by_cases hx : IsPoly L 0 X
  swap
  · simp only [relabelRemainder,dif_neg hx,dif_neg (mt (poly i).mp hx)]
  have hy := (poly i).mpr hx
  rw [relabelRemainder,relabelRemainder,dif_pos hy,dif_pos hx]
  have he : ∀ {Y Z : Finset Blk}, Z = Mirror.mirror i Y → ∀ φ ψ,
      Rel i φ ψ → v Z ψ = u Y φ := by
    rintro Y _ rfl
    exact h Y
  refine he (by simp only [Mirror.mirror,image_image]; rfl) _ _ ?_
  intro x y hyx a
  exact hr ((layerBlockEquiv hx.2 1).symm x) ((layerBlockEquiv hy.2 1).symm y)
    (show blockAtLayer 0 y.val = reflectBlock i (blockAtLayer 0 x.val) by rw [hyx]; rfl) a

lemma minus (h : Matches i u v) (h' : Matches i w z) : Matches i (u-w) (v-z) :=
  fun X _ _ hr => congrArg₂ (· - ·) (h X _ _ hr) (h' X _ _ hr)

lemma plus (h : Matches i u v) (h' : Matches i w z) : Matches i (u+w) (v+z) :=
  fun X _ _ hr => congrArg₂ (· + ·) (h X _ _ hr) (h' X _ _ hr)

lemma zero (i : Fin 3) : Matches i (0 : RemainderData σ hσ) 0 := fun _ _ _ _ => rfl

variable {k k' w w' : Data A}

lemma bulk (hc : A.Critical g m) (n : ℕ) :
    Matches i (A.bulkInput g m n) (A.bulkInput g m n) :=
  Mirror.input i _ (hc.adm n).support (hc.adm n).symmetry A.J.D

lemma corner_eq (hc : A.Critical g m) (hs : SourcePair i j j') (n : ℕ)
    (hk : Matches i k k') (hw : Matches i w w') (a b : ℂ) :
    Matches i (corner A g m n j k w a b) (corner A g m n j' k' w' a b) := by
  intro Z φ ψ h
  by_cases hz : IsPoly P.L 1 Z
  swap
  · simp only [corner,if_neg hz,if_neg (mt (poly i).mp hz)]
  have hm (X) (hx : IsPoly P.L 0 X) := jet_rule A.local_est P.odd.pos (hc.adm n) i hx
  have hf (W l) :
      stepF₀ P.L ε A.J.D.cov A.J.M.P (A.input g m n) (Mirror.mirror i W) (reflectBlock i l) =
        stepF₀ P.L ε A.J.D.cov A.J.M.P (A.input g m n) W l :=
    F₀_eq P.odd i hm A.J.D _ _ W l
  simp only [corner,if_pos hz,if_pos ((poly i).mpr hz),nb_map]
  refine mirror_finite (M := A.J.M) P.odd i _
    (h.fine_weight P.odd ε A.J.D.cov _ _) ?_ (h.fine_difference P.odd ε A.J.D.cov _ _) ?_ ?_ _
  · intro X ζ
    have hu : (∀ x ∈ Mirror.mirror i X, up (L := P.L) x ∈ Mirror.mirror i Z) ↔
        (∀ x ∈ X, up (L := P.L) x ∈ Z) := by
      simp only [Mirror.mirror,forall_mem_image,parent P.odd]
      exact forall_congr' fun x => forall_congr' fun _ => Mirror.mem i (up (L := P.L) x) Z
    by_cases hx : ∀ x ∈ X, up (L := P.L) x ∈ Z
    · have he := (Rel.smooth i _ _ ζ).add (h.shrink P.odd (scalingDimension ε) hx (hu.mpr hx))
      rw [dif_pos (hu.mpr hx),dif_pos hx,bulk hc n X _ _ he,hk X _ _ he,hw X _ _ he,hs.weight]
    · rw [dif_neg (mt hu.mp hx),dif_neg hx]
  · intro W l
    by_cases hl : l ∈ Z
    · have hl' := (Mirror.mem i l Z).mpr hl
      simp only [dif_pos hl,dif_pos hl',hf]
      exact congrArg (_ + ·) (F₁_eq P.odd i hm A.J.D
        (h.restrict (singleton_subset_iff.mpr hl) (singleton_subset_iff.mpr hl')) _ _ W)
    · simp only [dif_neg hl,dif_neg (mt (Mirror.mem i l Z).mp hl)]
  · intro l
    rw [← sm_reflect P.odd.pos, sum_image (injX i).injOn]
    exact sum_congr rfl fun W _ => hf W l

lemma step (hc : A.Critical g m) (hs : SourcePair i j j') (n : ℕ) (hk : Matches i k k') :
    Matches i (oneMark A g m n j k) (oneMark A g m n j' k') :=
  (corner_eq hc hs n hk (zero i) 1 0).minus (corner_eq hc hs n hk (zero i) 0 0)

lemma join (hc : A.Critical g m) (hs : SourcePair i j j') (n : ℕ)
    (hk : Matches i k k') (hw : Matches i w w') :
    Matches i (Volume.merge A g m n j k w) (Volume.merge A g m n j' k' w') :=
  let h := corner_eq hc hs n hk hw
  (((h 1 1).minus (h 1 0)).minus (h 0 1)).plus (h 0 0)

lemma run (hc : A.Critical g m) (hs : SourcePair i j j') (n l : ℕ) (hk : Matches i k k') :
    Matches i (propagate A g m n j k l) (propagate A g m n j' k' l) := by
  induction l with
  | zero => exact hk
  | succ l ih =>
    rw [propagate,propagate]
    exact (step hc (hs.iterate _ _ l) _ ih).relabel _

end Matches
end
end ConformalQFT.Radial.Mark
