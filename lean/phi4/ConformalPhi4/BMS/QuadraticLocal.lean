import ConformalPhi4.BMS.QuadraticScale

/-! 局部项的对称化和逐块抽取，包括四条收缩线的真空项。 -/
open MeasureTheory Finset Filter
namespace ConformalPhi4.BMS.Order.Interpolation.Quad
open Flow Flow.FC Tiling Classical QEstimate Moment
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option Elab.async false
variable {σ L : ℕ} {hσ : 2 ≤ σ} {Z : Finset Blk} {K₁ ε : ℝ}
  {D : CovarianceData K₁ σ L ε} {M : FluctuationLaw D}

lemma fee_int (D : CovarianceData K₁ σ L ε) (g : ℂ) (hz : IsPoly L 1 Z) (φ : Field σ hσ Z) :
    IntegrableOn (fee D g φ) (tX Z) := by
  have hc : Continuous (D.cov.C) := sm_cont D.C
  have hp : Continuous (D.cov.Cp) := sm_cont D.Cp
  have hd : Continuous delta := continuous_fst.sub continuous_snd
  have hh : Continuous (high D) :=
    continuous_const.mul (hc.comp (continuous_const_smul _))
  refine value_int hz φ (F := fun p => g^2 * (localPart p.1 (D.cov.Cp 0)
    (high D (delta p.2.2)) (D.cov.Cp (delta p.2.2)) : ℂ)) ?_
  unfold localPart wick4 wick2
  fun_prop

lemma swap_int {f : Pair → ℂ} (hi : IntegrableOn f (tX Z)) :
    IntegrableOn (fun z => f z.swap) (tX Z) ∧
      (∫ z in tX Z, f z.swap) = ∫ z in tX Z, f z := by
  have he : (fun z : Pair => (tX Z).indicator f z.swap) =
      (tX Z).indicator (fun z => f z.swap) := by
    rw [← swap_region Z] -- the swap is an involution
    funext z
    have hm : z.swap ∈ tX Z ↔ z ∈ tX Z := Set.ext_iff.mp (swap_region Z) z
    simp only [Set.indicator,Set.mem_preimage,Prod.swap_swap,hm]
  have h := hi.integrable_indicator (tX_meas Z)
  rw [Measure.volume_eq_prod] at h
  constructor
  · rw [← integrable_indicator_iff (tX_meas Z),← he,Measure.volume_eq_prod]
    exact h.swap
  · rw [← integral_indicator (tX_meas Z),← he,← integral_indicator (tX_meas Z),
      Measure.volume_eq_prod,integral_prod_swap]

lemma fee_block (D : CovarianceData K₁ σ L ε) (g : ℂ) (hl : 0 < L)
    (hz : IsPoly L 1 Z) (φ : Field σ hσ Z) (l : Z) :
    (∫ x in cb l.val, ∫ y : E3, (tX Z).indicator (fee D g φ) (x,y)) =
      extractQ L (scalingDimension ε) D.cov g Z
        (restrictField (singleton_subset_iff.mpr l.property) φ) := by
  rw [extractQ,← integral_const_mul]
  refine setIntegral_congr_fun (cb_meas _) fun x hx => ?_
  let S := {y | (x,y) ∈ tX Z}
  let k (p : ℕ) (y : E3) := covariancePower L (scalingDimension ε) D.cov p (x-y)
  let t := fieldValue φ x
  let c := D.cov.Cp 0
  have hi (p) : IntegrableOn (k p) S :=
    ((integrable_comp_sub_left _ x).mpr (covariancePower_integrable D hl p)).integrableOn
  have he : (fun y => (tX Z).indicator (fee D g φ) (x,y)) = S.indicator
      (fun y => g^2 * ((36*k 2 y * wick4 c t + 48*k 3 y * wick2 c t + 12*k 4 y : ℝ) : ℂ)) := by
    funext y
    by_cases hy : (x,y) ∈ tX Z
    · rw [Set.indicator_of_mem hy,Set.indicator_of_mem (show y ∈ S from hy)]; rfl
    · rw [Set.indicator_of_notMem hy,Set.indicator_of_notMem (show y ∉ S from hy)]
  dsimp only
  rw [he,integral_indicator (show MeasurableSet S from measurable_prodMk_left (tX_meas Z)),
    integral_const_mul]
  erw [integral_complex_ofReal,integral_add
    ((((hi 2).const_mul 36).mul_const (wick4 c t)).add
      (((hi 3).const_mul 48).mul_const (wick2 c t))) ((hi 4).const_mul 12),
    integral_add (((hi 2).const_mul 36).mul_const (wick4 c t))
      (((hi 3).const_mul 48).mul_const (wick2 c t))]
  simp only [integral_mul_const,integral_const_mul,wick4,wick2,t,c,
    val_block hz φ l.property hx]
  push_cast
  rfl

def subtraction (D : CovarianceData K₁ σ L ε) (g : ℂ) (φ : Field σ hσ Z)
    (W : Finset Blk) (l : Blk) :=
  if hl : l ∈ Z then extractQ L (scalingDimension ε) D.cov g W
    (restrictField (singleton_subset_iff.mpr hl) φ) else 0

theorem fee_sum (D : CovarianceData K₁ σ L ε) (g : ℂ) (hl : 0 < L)
    (hz : IsPoly L 1 Z) (φ : Field σ hσ Z) :
    (∫ z in tX Z, fee D g φ z) =
      if Z ∈ SmA L (nb Z) then ∑ i ∈ Z, subtraction D g φ Z i else 0 := by
  split
  · let F := (tX Z).indicator (fee D g φ)
    have hi : Integrable F (volume.prod volume) := (fee_int D g hz φ).integrable_indicator (tX_meas _)
    let f (x : E3) := ∫ y, F (x,y)
    have he : (∫ x in blockRegion Z, f x) = ∫ x, f x := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      exact integral_eq_zero_of_ae (ae_of_all _ fun y => Set.indicator_of_notMem (fun h => by
        obtain ⟨a,ha,_,_,h₁,_⟩ := (show (x,y) ∈ tX Z from h)
        exact hx (Set.mem_iUnion₂.mpr ⟨a,ha,h₁⟩)) _)
    rw [← integral_indicator (tX_meas _),Measure.volume_eq_prod,integral_prod F hi,← he,
      blockRegion,integral_biUnion_finset _ (fun x _ => cb_meas x) (FSp.cb_disj hz.2)
        (fun _ _ => hi.integral_prod_left.integrableOn),← sum_coe_sort Z,← sum_coe_sort Z]
    refine sum_congr rfl fun i _ => ?_
    rw [subtraction,dif_pos i.property]
    exact fee_block D g hl hz φ i
  · rename_i h
    rw [tX_empty (by by_contra hn; exact h (mem_SmA.mpr ⟨self_nb _,hz.1,by omega⟩)),
      setIntegral_empty]

lemma density_plus (hs : 4 ≤ σ) (hl : 0 < L) (D : CovarianceData K₁ σ L ε)
    (hz : IsPoly L 1 Z) (g : ℂ) (v w : WeightedKernels) (φ : Field σ hσ Z) :
    localQ L 1 g D.cov.Cp (v+w) φ =
      localQ L 1 g D.cov.Cp v φ + localQ L 1 g D.cov.Cp w φ := by
  have hc : CovBound K₁ D.Cp := fun a ha x hx => (D.shortDistance a ha x hx).2
  have he : EvenCov D.Cp := D.reflection_Cp
  have h (w : WeightedKernels) : localQ L 1 g D.cov.Cp w φ =
      g^2 * localQ L 1 1 D.cov.Cp w φ := by simp [localQ]
  have h1 : (1:ℂ) • w = w := by
    apply weighted_ext; funext p
    exact one_smul ℂ (w.data p)
  have ha := Line.q_affine hs hl hz hc he v w 1 g φ
  rw [h1,one_mul,mul_add] at ha
  rw [h v,h w]; exact ha

def oldPart (D : CovarianceData K₁ σ L ε) (u : StepInput σ hσ) (φ : Field σ hσ Z)
    (X : Finset Blk) := ∫ z in tX X, density u.g u.w (remain D) (background L ε φ) z
def newPart (D : CovarianceData K₁ σ L ε) (u : StepInput σ hσ) (φ : Field σ hσ Z)
    (X : Finset Blk) := ∫ z in tX X, born D u.g (background L ε φ) z

theorem coefficient (H : Params M) (u : StepInput σ hσ)
    {v : WeightedKernels} (hv : CovarianceKernels L ε D.cov v)
    (hz : IsPoly L 1 Z) (φ : Field σ hσ Z) :
    let g := coupling L ε u.g
    (∑ X ∈ index L Z, oldPart D u φ X) + (∑ X ∈ index L Z, newPart D u φ X) =
      localQ L 1 g D.cov.Cp (v + transport H.ho ε u.w) φ +
        (if Z ∈ SmA L (nb Z) then ∑ i ∈ Z, subtraction D g φ Z i else 0) := by
  intro g
  have hc : CovBound K₁ D.Cp := fun a ha x hx => (D.shortDistance a ha x hx).2
  have hi (w : WeightedKernels) : IntegrableOn (density g w D.cov.Cp (fieldValue φ)) (tX Z) :=
    density_int H.hs H.hl hz hc D.reflection_Cp g w φ
  have hf := fee_int D g hz φ
  obtain ⟨hs,he⟩ := swap_int hf
  have hn : IntegrableOn (fresh D g v φ) (tX Z) := (hi v).add ((hf.add hs).div_const 2)
  have ho : (∑ X ∈ index L Z, oldPart D u φ X) =
      localQ L 1 g D.cov.Cp (transport H.ho ε u.w) φ := by
    rw [q_eq hz,← partition H.ho hz (hi _)]
    exact sum_congr rfl fun X _ => scaling H.hl (tX X) _
      (ae_restrict_of_ae (old_scale D H.ho u.g u.w φ))
  have hb : (∑ X ∈ index L Z, newPart D u φ X) = ∫ z in tX Z, fresh D g v φ z := by
    rw [← partition H.ho hz hn]
    exact sum_congr rfl fun X _ => scaling H.hl (tX X) _
      (ae_restrict_of_ae (born_scale H.ho u.g hv φ))
  rw [ho,hb,density_plus H.hs H.hl D hz,← fee_sum D g H.hl hz φ,q_eq hz g v]
  unfold fresh
  erw [integral_add (hi v) ((hf.add hs).div_const 2),integral_div,integral_add hf hs,he]
  ring

end
end ConformalPhi4.BMS.Order.Interpolation.Quad
