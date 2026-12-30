import ConformalQFT.RadialGapReadMirror

/-! Reversing the field and the source. Symmetrizing the exterior
exponential thus tests just the even part of an arbitrary packet. -/
namespace ConformalQFT.Radial.Mark
open MeasureTheory Filter Topology ConformalPhi4 Finset
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Dynamics FSp
open Anchored Classical Frame.MobileSource
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε g m C B : ℝ} {A : D.Dynamics P ε} {U : PairPlan P}
    {F : Dynamics.Frame A g m C B} {ν : Law} {k w : Data A}
    {R M : ℝ} {r : ℕ} {f : ConformalQFT.Test}

lemma sign_weight (A : D.Dynamics P ε) (j : Flow.E3 → ℝ) (ζ : Sm) :
    Volume.weight A j (-ζ) = Volume.weight A (-j) ζ := by
  have he : FluctuationLaw.smearSource (-j) = -FluctuationLaw.smearSource j := by
    funext u
    simp only [FluctuationLaw.smearSource,Pi.neg_apply,neg_mul,integral_neg]
  have hf : FluctuationLaw.smearSource j (-ζ) = -FluctuationLaw.smearSource j ζ := by
    unfold FluctuationLaw.smearSource
    rw [← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun x => mul_neg _ _)
  unfold Volume.weight Source.factor
  rw [he,ProbabilityTheory.variance_neg,hf,Pi.neg_apply]

lemma sign_step (A : D.Dynamics P ε) (Λ : Finset Blk)
    {v : Blk → ℂ} {K K' : Finset Blk → Sm → ℂ} {p p' : Blk → Sm → ℂ}
    (hK : ∀ X ζ, K X (-ζ) = K' X ζ) (hp : ∀ x ζ, p x (-ζ) = p' x ζ)
    (F : Finset Blk → Blk → ℂ) (E : Blk → ℂ) (Z : Finset Blk) :
    finiteStep P.L A.J.M.P Λ v K p F E Z = finiteStep P.L A.J.M.P Λ v K' p' F E Z := by
  have he : fluctStep P.L A.J.M.P (kids P.L Λ) v K p =
      fluctStep P.L A.J.M.P (kids P.L Λ) v K' p' := by
    funext Y
    unfold fluctStep Reblock.𝒮 Extraction.act
    refine sum_congr rfl fun S _ => ?_
    unfold Reblock.wgt
    split_ifs
    · dsimp only
      rw [A.J.M.integral_flip]
      simp only [Pi.mul_apply,prod_apply,hK,hp]
    · rfl
  simp only [finiteStep,he]

lemma sign_corner (hc : A.Critical g m) (j : Flow.E3 → ℝ) (n : ℕ) (a b : ℂ) :
    flipData (corner A g m n j k w a b) = corner A g m n (-j) (flipData k) (flipData w) a b := by
  have hv (X) (φ) : A.bulkInput g m n X (-φ) = A.bulkInput g m n X φ :=
    stepInputK_neg (hc.adm n).support (hc.adm n).symmetry _ X φ
  funext Z φ
  by_cases hz : IsPoly P.L 1 Z
  swap
  · simp only [flipData,corner,if_neg hz]
  change corner _ _ _ _ _ _ _ _ _ _ (-φ) = _
  simp only [corner,if_pos hz,stepF₁,map_neg,extractF₁_neg P.odd,
    BMS.potential_neg MeasurableSet.univ]
  refine sign_step A _ ?_ ?_ _ _ _
  · intro X ζ
    simp only [map_neg,← neg_add,hv,sign_weight,flipData]
  · intro x ζ
    simp only [localP,map_neg,← neg_add,BMS.potential_neg MeasurableSet.univ]

lemma sign_source (L : ℕ) (δ : ℝ) (j : Flow.E3 → ℝ) (l : ℕ) :
    sourceAt L δ (-j) l = -sourceAt L δ j l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [sourceAt_succ,sourceAt_succ,ih]
    funext x
    simp [nextSource]

lemma relabel_flip (A : D.Dynamics P ε) (k : Data A) :
    flipData (relabelRemainder P.L 0 1 k) = relabelRemainder P.L 0 1 (flipData k) :=
  flip_relabel (fun _ _ _ => rfl) P.odd.pos

lemma sign_run (hc : A.Critical g m) (j : Flow.E3 → ℝ) (n l : ℕ) :
    flipData (propagate A g m n j k l) = propagate A g m n (-j) (flipData k) l := by
  have h (u v : Data A) : flipData (u-v) = flipData u - flipData v := rfl
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [propagate,propagate,relabel_flip A,oneMark,h,sign_corner hc,sign_corner hc,ih,sign_source]
    rfl

lemma sign_collision (hc : A.Critical g m) (j : Flow.E3 → ℝ) (n l : ℕ) :
    flipData (collision A g m n j k w l) = collision A g m n (-j) (flipData k) (flipData w) l := by
  have h (u v : Data A) : flipData (u-v) = flipData u - flipData v := rfl
  have ha (u v : Data A) : flipData (u+v) = flipData u + flipData v := rfl
  simp only [collision,relabel_flip A,Volume.merge,ha,h,sign_corner hc,sign_run hc,neg_zero,sign_source]

lemma sign_terminal (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (k : Data A) :
    Limit.terminal A g m n (flipData k) = Limit.terminal A g m n k := by
  simp only [Limit.terminal,flipData,neg_zero]

lemma sign_series (hc : A.Critical g m) (j : Flow.E3 → ℝ) (n l : ℕ) :
    series A g m n l (-j) (flipData k) (flipData w) = series A g m n l j k w := by
  have hw : propagate A g m n 0 (flipData w) l = flipData (propagate A g m n 0 w l) := by
    rw [sign_run hc,neg_zero]
  rw [series,series,hw,← sign_run hc j]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun a _ => ?_)
  · simp only [Limit.separate,flipData,neg_zero]
  rw [← sign_collision hc, sign_source, ← sign_run hc, sign_terminal]

lemma sign_move (A : D.Dynamics P ε) (H : Sm) (k : Data A) :
    Limit.move A (-H) (flipData k) = flipData (Limit.move A H k) := by
  funext X φ
  simp only [Limit.move,flipData,map_neg,neg_add,neg_neg]

lemma sign_unit (hc : A.Critical g m) (n : ℕ) (W : Finset Blk) :
    flipData (Limit.unitMark A g m n W) = Limit.unitMark A g m n W := by
  have hv (X) (φ) : A.bulkInput g m n X (-φ) = A.bulkInput g m n X φ :=
    stepInputK_neg (hc.adm n).support (hc.adm n).symmetry _ X φ
  funext X φ
  have he : Limit.readAt A (A.bulkInput g m n) (-φ) = Limit.readAt A (A.bulkInput g m n) φ := by
    funext Y
    simp only [Limit.readAt,map_neg,hv]
  simp only [Limit.unitMark,flipData,he,Limit.readAt,map_neg,Limit.potentialAt,
    BMS.potential_neg MeasurableSet.univ]

lemma sign_seed (hc : A.Critical g m) (n : ℕ) (W : Finset Blk) (H : Sm) :
    unitData A g m n W (-H) = flipData (unitData A g m n W H) := by
  rw [unitData,unitData,← sign_move,sign_unit hc]

lemma sign_combined (hc : A.Critical g m) (j : Flow.E3 → ℝ) (n l : ℕ) (W : Finset Blk) (H : Sm) :
    Volume.combined A g m n l W (-H) (-j) (flipData k) = Volume.combined A g m n l W H j k := by
  have he : Limit.contact A g m n W (flipData k) = flipData (Limit.contact A g m n W k) :=
    (EndPoint.contact_flip hc n k).symm
  rw [Volume.combined,Volume.combined,sign_seed hc,sign_move,sign_series hc,he,sign_move,
    ← sign_run hc,sign_terminal]

lemma sign_offset (A : D.Dynamics P ε) (n : ℕ) (f : ConformalQFT.Test) :
    Initial.offset A n (-f) = -Initial.offset A n f := by
  ext x
  change (Initial.offset A n (-f) : Flow.E3 → ℝ) x = -(Initial.offset A n f : Flow.E3 → ℝ) x
  rw [Initial.offset,Initial.offset,Initial.H_shift,Initial.H_shift,← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun y => mul_neg _ _)

lemma sign_den (hc : A.Critical g m) (n l r : ℕ) (f : ConformalQFT.Test) :
    den A g m n l r 0 (-f) = den A g m n l r 0 f := by
  let : NeZero P.L := ⟨P.odd.pos.ne'⟩
  have he : Initial.mobileSeed A g m n r 0 (-f) =
      flipData (Initial.mobileSeed A g m n r 0 f) := by
    rw [Initial.mobileSeed,Initial.mobileSeed,sign_offset]
    exact sign_seed hc n _ _
  rw [den,den,price_eq,price_eq,he,show ⇑(-f) ∘ euclid = -(⇑f ∘ euclid) from rfl,
    ← sign_run hc,sign_terminal]

lemma signed_bounded (hf : Initial.BoundedTest R M f) : Initial.BoundedTest R M (-f) := by
  refine ⟨by simpa using hf.1,hf.2.1,fun a ha x => ?_⟩
  rw [show Initial.raw (-f) = -Initial.raw f from rfl,map_neg]
  exact (abs_neg _).trans_le (hf.2.2 a ha x)

lemma read_symm (d : Limit.PointCase F U ν) (hf : Initial.BoundedTest R M f)
    (hr : R+2 ≤ (r:ℝ)) (n l : ℕ) (v : A.RealV) :
    (response A g m n l r v f + response A g m n l r v (-f))/2 =
      response A g m n l r (A.realEven v) f := by
  let w : A.RealV := ⟨Anchored.flip v.val,fun X φ => v.property X (-φ)⟩
  have he {u : ConformalQFT.Test} (hu : Initial.BoundedTest R M u) :=
    Limit.reading_formula d.ready.1 d.ready.2.1 d.ready.2.2.1 F.critical hu.compact
      ((show Initial.TestAt 0 R M u from hu).encloses hr) n l
  have h : response A g m n l r v (-f) = response A g m n l r w f := by
    let : NeZero P.L := ⟨P.odd.pos.ne'⟩
    have hw : v.val.val = flipData w.val.val := by
      funext X φ
      change v.val.val X φ = v.val.val X (- -φ)
      rw [neg_neg]
    have hh := sign_run (k := w.val.val) F.critical 0 n l
    rw [neg_zero] at hh
    unfold response
    rw [he (signed_bounded hf),he hf,sign_offset,sign_den F.critical,hw,
      show ⇑(-f) ∘ euclid = -(⇑f ∘ euclid) from rfl, sign_combined F.critical,price_eq,price_eq,
      ← hh, sign_terminal]
  have ha := d.lin hf.compact ((show Initial.TestAt 0 R M f from hf).encloses hr) n l
  have hv : v + (-1:ℝ) • A.realEven v = A.realEven v + (-1:ℝ) • w := by
    have h₀ : A.realEven v = (1/2:ℝ) • (v+w) := rfl
    rw [h₀]
    module
  rw [h]
  have hh := congrFun (congrArg (response A g m n l r) hv) f
  unfold response at hh ⊢
  rw [ha,ha] at hh
  linarith

end
end ConformalQFT.Radial.Mark
