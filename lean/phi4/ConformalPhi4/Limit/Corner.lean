import ConformalPhi4.Limit.Input
import ConformalPhi4.WardTransfer
import ConformalPhi4.Volume.Transfer

/-! 零源差与规范 B9/B11 的对接。在独立副本中复核 B 线
WardUncovered、WardLocalCorner、WardCorner 的局部公式。
此处的提取局部性由 Volume.extr_subset 提供。 -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Tiling BMS Classical
set_option maxHeartbeats 900000
section
variable {L σ : ℕ} {hσ : 2 ≤ σ} {y : Blk} {X Y Z : Finset Blk}

def coarseDensity (L : ℕ) (e : ℝ) (g m : ℂ) (c : ℝ) (t : ℝ) : ℂ :=
  ((L:ℝ)^e : ℝ) * g * (wick4 c t : ℂ) +
  ((L:ℝ)^((3+e)/2) : ℝ) * m * (wick2 c t : ℂ)

lemma scaled_density (hl : 0 < L) (e : ℝ) (g m : ℂ) (c t : ℝ) :
    let d := scalingDimension e
    g * (wick4 ((L:ℝ)^(-(2*d))*c) ((L:ℝ)^(-d)*t) : ℂ) +
      m * (wick2 ((L:ℝ)^(-(2*d))*c) ((L:ℝ)^(-d)*t) : ℂ) =
      (((L:ℝ)^3)⁻¹ : ℝ) • coarseDensity L e g m c t := by
  intro d
  have hp : 0 < (L:ℝ) := by exact_mod_cast hl
  have hs : (L:ℝ)^(-(2*d)) = ((L:ℝ)^(-d))^2 := by
    rw [← Real.rpow_mul_natCast hp.le]
    congr 1; push_cast; ring
  have hq (n : ℕ) : (L:ℝ)^(3-(n:ℝ)*d) = (L:ℝ)^3 * ((L:ℝ)^(-d))^n := by
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_natCast (L:ℝ) 3, ← Real.rpow_add hp]
    congr 1; push_cast; ring
  have h₄ : (L:ℝ)^e = (L:ℝ)^3 * ((L:ℝ)^(-d))^4 := by
    rw [← hq]; congr 1; unfold d scalingDimension; push_cast; ring
  have h₂ : (L:ℝ)^((3+e)/2) = (L:ℝ)^3 * ((L:ℝ)^(-d))^2 := by
    rw [← hq]; congr 1; unfold d scalingDimension; push_cast; ring
  rw [hs,coarseDensity,h₄,h₂,Complex.real_smul]
  unfold wick4 wick2
  push_cast
  have hL : (L:ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  field_simp

/-- Reassemble an integral over the scaled union, allowing a separate integrand per block. -/
theorem sum_scaled_cells (ho : Odd L) (hx : ∀ x ∈ X, x.lev = 0)
    (hz : ∀ z ∈ Z, z.lev = 1) (hu : ∀ x ∈ X, up (L := L) x ∈ Z)
    (f : Z → E3 → ℂ) (hf : ∀ z, IntegrableOn (f z) (cb z.val)) :
    (∑ x : X, ∫ r in (L:ℝ)⁻¹ • cb x.val, f ⟨_,hu _ x.property⟩ r) =
      ∑ z : Z, ∫ r in scaledRegion L X ∩ cb z.val, f z r := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast ho.pos
  let a := (Homeomorph.smulOfNeZero ((L:ℝ)⁻¹) (inv_ne_zero hp.ne') : E3 ≃ₜ E3).toMeasurableEquiv
  have hsum (z : Z) : (∫ r in scaledRegion L X ∩ cb z.val, f z r) =
      ∑ x : X, ∫ r in ((L:ℝ)⁻¹ • cb x.val) ∩ cb z.val, f z r := by
    unfold scaledRegion
    rw [Set.iUnion₂_inter]
    rw [sum_coe_sort X (fun x => ∫ r in ((L:ℝ)⁻¹ • cb x) ∩ cb z.val, f z r)]
    exact integral_biUnion_finset _ (fun x _ => (a.measurableSet_image.2 (cb_meas x)).inter
      (cb_meas _)) (fun _ hu _ hv hn => (scaled_disj ho.pos hx hu hv hn).mono
        Set.inter_subset_left Set.inter_subset_left)
      (fun _ _ => (hf z).mono_set Set.inter_subset_right)
  simp_rw [hsum]
  rw [sum_comm (s := (univ : Finset Z))]
  apply sum_congr rfl
  intro x _
  let u : Z := ⟨_,hu _ x.property⟩
  rw [sum_eq_single_of_mem u (mem_univ _)]
  · have huL : (L:ℝ)⁻¹ • cb x.val ⊆ cb u.val := shrink_cb ho x.val
    rw [Set.inter_eq_left.mpr huL]
  · intro z _ hne
    have hd : Disjoint ((L:ℝ)⁻¹ • cb x.val) (cb z.val) :=
      (FSp.cb_disj hz u.property z.property (fun h => hne (Subtype.ext h.symm))).mono_left
        (shrink_cb ho x.val)
    rw [Set.disjoint_iff_inter_eq_empty.mp hd,setIntegral_empty]

lemma fine_potential_cell (ho : Odd L) (e : ℝ) (g m : ℂ) (c : ℝ)
    (hu : ∀ x ∈ Y, up (L := L) x ∈ Z) (φ : BMS.Field σ hσ Z) {l : Blk} (hl : l ∈ Y) :
    potential Set.univ g m ((L:ℝ)^(-(2*scalingDimension e))*c)
      (restrictField (singleton_subset_iff.mpr hl) (shrinkField ho (scalingDimension e) hu φ)) =
      ∫ r in (L:ℝ)⁻¹ • cb l, coarseDensity L e g m c (fieldTrace φ ⟨_,hu _ hl⟩ (zeroIndex 2) r) := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast ho.pos
  have hsingle : (univ : Finset (↥({l} : Finset Blk))) = {⟨l, mem_singleton_self l⟩} := by
    ext x
    simp [Subtype.ext_iff, mem_singleton.1 x.property]
  simp only [potential,hsingle,sum_singleton,Set.univ_inter]
  let f := fun r => coarseDensity L e g m c (fieldTrace φ ⟨_,hu _ hl⟩ (zeroIndex 2) r)
  refine Eq.trans (b := ∫ r in cb l, (((L:ℝ)^3)⁻¹ : ℝ) • f ((L:ℝ)⁻¹ • r)) ?_ ?_
  · apply setIntegral_congr_fun (cb_meas l)
    intro r hr
    have ht := trace_shrinkField ho hu (scalingDimension e) φ ⟨l,hl⟩ (zeroIndex 2) (cb_sub_cube hr)
    rw [show order (zeroIndex 2).val = 0 from rfl,Nat.cast_zero,sub_zero] at ht
    dsimp only
    have he := trace_restrictField (singleton_subset_iff.mpr hl) (shrinkField ho (scalingDimension e) hu φ)
      ⟨l,mem_singleton_self l⟩ (zeroIndex 2) (cb_sub_cube hr)
    rw [he]; erw [ht]
    exact scaled_density ho.pos e g m c _
  · rw [integral_smul,Measure.setIntegral_comp_smul_of_pos (volume : Measure E3) f _
      (inv_pos.mpr hp)]
    simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,inv_pow,inv_inv]
    rw [inv_smul_smul₀ (by positivity)]

def uncovered (L : ℕ) (e : ℝ) (D : Cov) (g m : ℂ) (X : Finset Blk) (φ : BMS.Field σ hσ Z) :=
  Complex.exp (-potential (blockRegion Z \ scaledRegion L X)
    (((L:ℝ)^e : ℝ) * g) (((L:ℝ)^((3+e)/2) : ℝ) * m) (D.Cp 0) φ)

theorem uncovered_eq (ho : Odd L) (e : ℝ) (D : Cov) (g m : ℂ)
    (hz : ∀ z ∈ Z, z.lev = 1) (hx : X ⊆ kids L Z) (φ : BMS.Field σ hσ Z) :
    (∏ l ∈ kids L Z \ X, singleWeight g m (ctAt L e D) l
      (shrinkField ho (scalingDimension e) (fun _ h => (mem_kids ho (i := 0) hz).mp h) φ)) =
      uncovered L e D g m X φ := by
  let W := kids L Z \ X
  let f (z : Z) (r : E3) := coarseDensity L e g m (D.Cp 0) (fieldTrace φ z (zeroIndex 2) r)
  have hf (z : Z) : IntegrableOn (f z) (cb z.val) := by
    apply IntegrableOn.mono_set _ cb_sub_cube
    apply ContinuousOn.integrableOn_compact (cube_compact z.val.pos)
    have ht := ((fieldHasTraces φ).1 z (zeroIndex 2)).1
    unfold f coarseDensity wick4 wick2
    fun_prop
  have hw (x) (h : x ∈ W) := (mem_sdiff.mp h).1
  have hu (x) (h : x ∈ W) := (mem_kids ho (i := 0) hz).mp (hw x h)
  have hs := sum_scaled_cells ho (fun x h => kids_level ho (i := 0) hz x (hw x h)) hz hu f hf
  unfold uncovered
  rw [← scaled_erase ho (i := 0) hz hx,potential]
  change _ = Complex.exp (-∑ z : Z, ∫ r in scaledRegion L W ∩ cb z.val, f z r)
  rw [← hs,← sum_neg_distrib,Complex.exp_sum]
  rw [← prod_coe_sort W]
  refine prod_congr rfl fun l _ => ?_
  rw [singleWeight,dif_pos (hw _ l.property),ctAt,fine_potential_cell]
  exact hw _ l.property

open Step Polymer Extraction Reblock Cluster

lemma fluctuation_local (ho : Odd L) {A : Finset Blk} (hA : ∀ x ∈ A, x.lev = 1)
    (hZ : Z ⊆ A) (μ : Measure Sm) {v v' : Blk → ℂ}
    {K K' : Finset Blk → Sm → ℂ} {P P' : Blk → Sm → ℂ}
    (hv : ∀ x, up (L := L) x ∈ Z → v x = v' x)
    (hk : ∀ X, (∀ x ∈ X, up (L := L) x ∈ Z) → K X = K' X)
    (hp : ∀ x, up (L := L) x ∈ Z → P x = P' x) :
    fluctStep L μ (kids L A) v K P Z = fluctStep L μ (kids L (nb Z)) v' K' P' Z := by
  have hz (l) (hl : l ∈ Z) := hA l (hZ hl)
  have h := agree_nb ho (i := 0) hA (nb_lev hz) hZ (self_nb Z)
  refine act_local h.obj₁ h.cl_eq fun S _ _ _ he => ?_
  have hm (x) (hx : x ∈ occ S) : up (L := L) x ∈ Z := he ▸ mem_supp_cl hx
  rw [wgt,wgt]
  split_ifs
  swap
  · rfl
  have hu : units (up (L := L)) (kids L A) Z = units (up (L := L)) (kids L (nb Z)) Z := by
    ext x; simp only [units,mem_filter]; exact h.mem x
  rw [he,hu,prod_congr (rfl : S.toLeft = S.toLeft)
      (fun X hx => hk _ fun x h => hm _ (mem_union_left _ (mem_U.mpr ⟨X,hx,h⟩))),
    prod_congr (rfl : S.toRight = S.toRight) (fun x hx => hp _ (hm _ (mem_union_right _ hx)))]
  refine congrArg (_ * ·) (prod_congr rfl fun x hx => ?_)
  have hx' := (mem_sdiff.mp hx).1
  exact hv x (mem_filter.mp hx').2

lemma fluctuation_disconnected (ho : Odd L) (Λ : Finset Blk) (μ : Measure Sm)
    (v : Blk → ℂ) (K : Finset Blk → Sm → ℂ) (P : Blk → Sm → ℂ)
    (hk : ∀ X, ¬ Conn (Tch L) X → K X = 0) (hn : ¬ Conn (Tch L) Z) :
    fluctStep L μ Λ v K P Z = 0 := by
  refine act_conn (fun S _ hne a ha => ?_) hn
  rcases a with X|l
  · refine conn_image (T := Tch L) (q := up (L := L)) (X := X) (fun x y => tch_mono (sub_up ho x) (sub_up ho y)) ?_
    by_contra hX
    apply hne
    rw [wgt]; split_ifs
    · rw [prod_eq_zero (mem_toLeft.mpr ha) (hk X hX),zero_mul]
      simp
    · rfl
  · exact conn_singleton _ _

def fineWeight (ho : Odd L) (e : ℝ) (D : Cov) (g m : ℂ) (φ : BMS.Field σ hσ Z) (x : Blk) :=
  if hx : up (L := L) x ∈ Z then
    Complex.exp (-potential Set.univ g m (ctAt L e D)
      (shrinkField ho (scalingDimension e) (X := {x}) (fun _ hy => (mem_singleton.mp hy).symm ▸ hx) φ))
  else 1

theorem blocked_fineWeight (ho : Odd L) (e : ℝ) (D : Cov) (g m : ℂ)
    (hz : ∀ x ∈ Z, x.lev = 1) (φ : BMS.Field σ hσ Z) :
    blockedWeight L (kids L (nb Z)) (fineWeight ho e D g m φ) =
    fun l => if hl : l ∈ Z then Complex.exp (-coarsePotential L e D g m
      (restrictField (singleton_subset_iff.mpr hl) φ)) else 1 := by
  funext l
  unfold blockedWeight Extraction.wt
  by_cases hl : l ∈ Z
  swap
  · rw [dif_neg hl]
    refine prod_eq_one fun x hx => ?_
    rw [fineWeight,dif_neg (fun hm => hl ((mem_filter.mp hx).2 ▸ hm))]
  rw [dif_pos hl]
  have h₁ : ∀ x ∈ ({l} : Finset Blk), x.lev = 1 := by simpa using hz l hl
  have he : ((kids L (nb Z)).filter fun x => up (L := L) x = l) = kids L {l} := by
    ext x
    rw [mem_filter,mem_kids ho (i := 0) (nb_lev hz),mem_kids ho (i := 0) h₁,mem_singleton]
    exact ⟨And.right,fun h => ⟨h.symm ▸ self_nb _ hl,h⟩⟩
  let ψ := restrictField (singleton_subset_iff.mpr hl) φ
  have hs := uncovered_eq ho e D g m h₁ (empty_subset _) ψ
  have hu : scaledRegion L ∅ = ∅ := by simp [scaledRegion]
  simp only [Finset.sdiff_empty,uncovered,hu,Set.sdiff_empty,potential_full] at hs
  rw [he]
  refine Eq.trans ?_ hs
  refine prod_congr rfl fun x hx => ?_
  have hx' := mem_singleton.mp ((mem_kids ho (i := 0) h₁).mp hx)
  rw [fineWeight,dif_pos (hx'.symm ▸ hl),singleWeight,dif_pos hx]
  rfl


def fineActivity (ho : Odd L) (e : ℝ) (K : ∀ X, Activity σ hσ X) (φ : BMS.Field σ hσ Z)
    (X : Finset Blk) (ζ : Sm) :=
  if hx : ∀ x ∈ X, up (L := L) x ∈ Z then
    K X (restrictSmooth σ hσ X ζ + shrinkField ho (scalingDimension e) hx φ) else 0

def fineDifference (ho : Odd L) (e : ℝ) (D : Cov) (g m : ℂ) (φ : BMS.Field σ hσ Z)
    (x : Blk) (ζ : Sm) :=
  if hx : up (L := L) x ∈ Z then
    localP g m (D.C 0) (ctAt L e D) (restrictSmooth σ hσ {x} ζ)
      (shrinkField ho (scalingDimension e) (X := {x}) (fun _ hy => (mem_singleton.mp hy).symm ▸ hx) φ)
  else 0

theorem fluctuation_inside (ho : Odd L) (e : ℝ) (D : Cov) (μ : Measure Sm)
    (g m : ℂ) (hz : IsPoly L 1 Z) (φ : BMS.Field σ hσ Z)
    {P : ∀ l : Blk, DoubleActivity σ hσ {l}} (hP : IsLocalP L e D g m P)
    {K : ∀ X, Activity σ hσ X} (hk : SupportedOnPolymers L 0 (fun X => K X))
    (hx : X ⊆ Z) :
    fluctStep L μ (kids L (nb Z)) (fineWeight ho e D g m φ)
        (fineActivity ho e K φ) (fineDifference ho e D g m φ) X =
      fluctuationFor L ho e D μ g m (fun Y => (K Y).shift) P X (restrictField hx φ) := by
  by_cases hX : IsPoly L 1 X
  · simp only [fluctuationFor,if_pos hX]
    refine fluctuation_local ho (nb_lev hz.2) (hx.trans (self_nb _)) μ ?_ ?_ ?_
    · intro x hu
      rw [fineWeight,dif_pos (hx hu),dif_pos hu]
      rfl
    · intro Y hy
      funext ζ
      rw [fineActivity,dif_pos (fun _ h => hx (hy _ h)),dif_pos hy]
      rfl
    · intro x hu
      have h₀ : x.lev = 0 := by
        have hh := hX.2 _ hu
        exact Nat.succ.inj hh
      funext ζ
      rw [fineDifference,dif_pos (hx hu),dif_pos hu,hP _ h₀]
      rfl
  · simp only [fluctuationFor,if_neg hX]
    refine fluctuation_disconnected ho _ _ _ _ _ ?_ (fun h => hX ⟨h,fun _ hm => hz.2 _ (hx hm)⟩)
    intro Y hn
    funext ζ
    unfold fineActivity
    split
    · exact hk _ (fun h => hn h.1) _
    · rfl

variable {K₁ e : ℝ} {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D}
  {u : StepInput σ hσ} {ho : Odd L} {K w : ∀ X, Activity σ hσ X}

theorem finite_output (T : StepLine M ho u K w y)
    (hs : SupportedOnPolymers L 0 (fun X => K X)) (hw : SupportedOnPolymers L 0 (fun X => w X))
    (z : ℂ) (hz : IsPoly L 1 Z) (φ : BMS.Field σ hσ Z) :
    let F₀ := stepF₀ L e D.cov M.P u
    let F₁ := stepF₁ L e D.cov M.P u
    T.output z Z φ =
      finiteStep L M.P (nb Z) (fineWeight ho e D.cov u.g u.m φ)
        (fineActivity ho e (perturb K w z) φ) (fineDifference ho e D.cov u.g u.m φ)
        (fun W l => if hl : l ∈ Z then F₀ W l + F₁ W l (restrictField (singleton_subset_iff.mpr hl) φ)
          else 0) (fun l => ∑ W ∈ sm L l, F₀ W l) Z := by
  intro F₀ F₁
  rw [StepLine.output,extractBackground,extractionFor,if_pos hz,finiteStep]
  rw [image_kids ho (i := 0) (nb_lev hz.2),blocked_fineWeight ho e D.cov u.g u.m hz.2 φ]
  symm
  unfold extractStep
  refine congrArg ((∏ l ∈ Z, Complex.exp (∑ W ∈ sm L l, F₀ W l))⁻¹ * ·)
    (Volume.extr_subset fun X hx => ?_)
  rw [dif_pos hx,congrFun (T.formula z) X]
  exact fluctuation_inside ho e D.cov M.P _ _ hz φ T.localP (perturb_supported hs hw z) hx

end
open Flow.FC.DCutoff Volume
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  {A : D.Dynamics P ε} {g m : ℝ} {n : ℕ} {k K : Family A} {y : Blk} {B : Finset Blk}

lemma weight_zero (A : D.Dynamics P ε) (ζ : Sm) : weight A 0 ζ = 1 := by
  have he : FluctuationLaw.smearSource (0 : E3 → ℝ) = 0 := by
    funext x; simp [FluctuationLaw.smearSource]
  simp [weight,Source.factor,he,ProbabilityTheory.variance_zero]

theorem corner_output (H : A.Critical g m)
    (T : StepLine A.J.M P.odd (A.input g m n) K k y)
    (hK : values K = A.bulkInput g m n)
    (hk : SupportedOnPolymers P.L 0 (values k)) (z : ℂ) :
    corner A g m n 0 (values k) 0 z 0 = T.output z := by
  have hs : SupportedOnPolymers P.L 0 (fun X => K X) := by
    unfold values at hK
    rw [hK]; exact stepInputK_supported _ (H.adm n).support
  funext Z φ
  by_cases hz : IsPoly P.L 1 Z
  · rw [finite_output T hs hk z hz φ]
    simp only [corner,if_pos hz,weight_zero,mul_one,zero_mul,add_zero]
    have he (X) (ψ) : A.bulkInput g m n X ψ + z * values k X ψ = perturb K k z X ψ := by
      rw [← hK]; rfl
    simp only [he]
    rfl
  · simp only [corner,if_neg hz,StepLine.output,extractBackground,extractionFor]
    erw [if_neg hz]

theorem oneMark_zero (H : A.Critical g m)
    (T : StepLine A.J.M P.odd (A.input g m n) K k y)
    (hK : values K = A.bulkInput g m n) (hk : SupportedOnPolymers P.L 0 (values k)) :
    oneMark A g m n 0 (values k) = T.marked := by
  rw [oneMark,corner_output H T hK hk,corner_output H T hK hk]
  rfl



end
end ConformalPhi4.Limit
