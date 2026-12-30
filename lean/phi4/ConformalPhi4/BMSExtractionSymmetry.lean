import ConformalPhi4.BMSExtractionGeometry
import ConformalPhi4.BMSGaussianSymmetry
import ConformalPhi4.BMSFieldMeasurable
import ConformalPhi4.BMSPotentialUpdate

/-! Transformations of the A11 extraction coefficients. -/

open Finset MeasureTheory
open scoped ENNReal

namespace ConformalPhi4.BMS

open Flow Flow.FC Tiling

private theorem relatedFields_smooth {σ : ℕ} {hσ : 2 ≤ σ} {X Y : Finset Blk}
    (b : Blk → Blk) (θ : E3 → E3) (s : MultiIndex → ℝ) (φ ψ : Sm)
    (hjet : ∀ a z, (pa a ψ : E3 → ℝ) z = s a * (pa a φ : E3 → ℝ) (θ z))
    (hmp : ∀ x ∈ X, MeasurePreserving θ (volume.restrict (cb (b x))) (volume.restrict (cb x))) :
    RelatedFields b θ s (restrictSmooth σ hσ X φ) (restrictSmooth σ hσ Y ψ) := by
  intro x hx a
  change (smoothL2 (b x.val) (pa a.val ψ) : E3 → ℝ) =ᵐ[volume.restrict (cb (b x.val))]
    fun z => s a.val * (smoothL2 x.val (pa a.val φ) : E3 → ℝ) (θ z)
  filter_upwards [smoothL2_ae (b x.val) (pa a.val ψ),
    (hmp x.val x.property).quasiMeasurePreserving.ae_eq (smoothL2_ae x.val (pa a.val φ))]
    with z h₁ h₂
  exact h₁.trans ((hjet a.val z).trans (congrArg (s a.val * ·) h₂).symm)

private theorem cb_shift (a : Fin 3 → ℤ) (x : Blk) :
    (fun z : E3 => z - fun i => (a i : ℝ)) ⁻¹' cb x = cb (translateBlock a x) := by
  ext z
  simp only [Set.mem_preimage, cb, Set.mem_ofPred_eq, Pi.sub_apply, translateBlock, Pi.add_apply, Int.cast_add]
  refine forall_congr' fun i => ?_
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    constructor <;> linarith

private theorem shift_cb_measurePreserving (a : Fin 3 → ℤ) (x : Blk) :
    MeasurePreserving (fun z : E3 => z - fun i => (a i : ℝ))
      (volume.restrict (cb (translateBlock a x))) (volume.restrict (cb x)) := by
  rw [← cb_shift a x]
  apply MeasurePreserving.restrict_preimage _ (cb_meas x)
  simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure E3)
    (-(fun i => (a i : ℝ)) : E3)

open Classical in
private theorem relatedFields_shift {σ : ℕ} {hσ : 2 ≤ σ} (a : Fin 3 → ℤ) (X : Finset Blk) (φ : Sm) :
    RelatedFields (translateBlock a) (fun z => z - fun i => (a i : ℝ)) (fun _ => 1)
      (restrictSmooth σ hσ X φ)
      (restrictSmooth σ hσ (X.image (translateBlock a)) (shiftSmooth (fun i => (a i : ℝ)) φ)) := by
  refine relatedFields_smooth _ _ _ _ _ (fun b z => ?_) (fun x _ => shift_cb_measurePreserving a x)
  rw [pa_shiftSmooth, shiftSmooth_apply, one_mul]

variable {K₁ ε : ℝ} {σ L : ℕ} {hσ : 2 ≤ σ} {D : CovarianceData K₁ σ L ε}

private theorem reflectE_volume_preserving (i : Fin 3) : MeasurePreserving (reflectE i) := by
  apply volume_preserving_pi (f := fun j t => if j = i then -(t : ℝ) else t)
  intro j
  by_cases h : j = i
  · simpa only [if_pos h] using Measure.measurePreserving_neg (volume : Measure ℝ)
  · simp only [if_neg h]
    exact MeasurePreserving.id (volume : Measure ℝ)

private theorem reflect_cubeInterior_preimage (i : Fin 3) (x : Blk) :
    reflectE i ⁻¹' cubeInterior x = cubeInterior (reflectBlock i x) := by
  ext z
  simp only [cubeInterior, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo,
    reflectE_apply, reflectBlock]
  refine forall_congr' fun j => ?_
  by_cases hj : j = i
  · simp only [if_pos hj, Int.cast_neg]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  · simp [hj]

private theorem reflect_cb_measurePreserving (i : Fin 3) (x : Blk) :
    MeasurePreserving (reflectE i) (volume.restrict (cb (reflectBlock i x))) (volume.restrict (cb x)) := by
  rw [← restrict_cubeInterior, ← restrict_cubeInterior, ← reflect_cubeInterior_preimage]
  exact (reflectE_volume_preserving i).restrict_preimage (cubeInterior_open x).measurableSet

open Classical in
private theorem relatedFields_reflect (i : Fin 3) (X : Finset Blk) (φ : Sm) :
    RelatedFields (reflectBlock i) (reflectE i) (fun b => (-1 : ℝ) ^ b i)
      (restrictSmooth σ hσ X φ)
      (restrictSmooth σ hσ (X.image (reflectBlock i)) (reflectSmooth i φ)) := by
  refine relatedFields_smooth _ _ _ _ _ (fun b z => ?_) (fun x _ => reflect_cb_measurePreserving i x)
  rw [pa_reflectSmooth]
  rfl

private theorem averagedR_transform (M : FluctuationLaw D) (u : StepInput σ hσ) {X Y : Finset Blk}
    (T : Sm → Sm) (hmp : MeasurePreserving T M.P M.P)
    (hadd : ∀ ζ φ : Sm, T ζ + T φ = T (ζ + φ))
    (hs : ∀ φ : Sm, u.R Y (restrictSmooth σ hσ Y (T φ)) = u.R X (restrictSmooth σ hσ X φ))
    (hreg : ∃ A : Activity σ hσ Y, A.toFun = u.R Y) (φ : Sm) :
    averagedR M.P (restrictSmooth σ hσ Y) (u.R Y) (restrictSmooth σ hσ Y (T φ)) =
      averagedR M.P (restrictSmooth σ hσ X) (u.R X) (restrictSmooth σ hσ X φ) := by
  let F := fun ζ : Sm => u.R Y (restrictSmooth σ hσ Y (ζ + T φ))
  have hF : Measurable F := by
    obtain ⟨A, hA⟩ := hreg
    change Measurable (fun ζ : Sm => u.R Y (restrictSmooth σ hσ Y (ζ + T φ)))
    rw [← hA]
    exact (activity_restrictSmooth_measurable A).comp (measurable_add_const _)
  simp only [averagedR, ← map_add]
  change (∫ ζ, F ζ ∂M.P) = _
  nth_rw 1 [← hmp.map_eq]
  rw [integral_map hmp.aemeasurable hF.aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ζ => by simp only [F, hadd, hs])

open Classical in
private theorem averagedR_shift (M : FluctuationLaw D) (u : StepInput σ hσ)
    (hs : RemainderSymmetry L 0 u.R) (a : Fin 3 → ℤ) {X : Finset Blk} (hX : IsPoly L 0 X)
    (hreg : ∃ A : Activity σ hσ (X.image (translateBlock a)), A.toFun = u.R (X.image (translateBlock a)))
    (φ : Sm) :
    let Y := X.image (translateBlock a)
    let shift := shiftSmooth (fun i => (a i : ℝ))
    averagedR M.P (restrictSmooth σ hσ Y) (u.R Y) (restrictSmooth σ hσ Y (shift φ)) =
      averagedR M.P (restrictSmooth σ hσ X) (u.R X) (restrictSmooth σ hσ X φ) := by
  exact averagedR_transform M u _ (M.measurePreserving_shiftSmooth _)
    (fun ζ φ => by ext z; rfl) (fun φ => hs.translation X hX a _ _ (relatedFields_shift a X φ)) hreg φ

open Classical in
private theorem averagedR_reflect (M : FluctuationLaw D) (u : StepInput σ hσ)
    (hs : RemainderSymmetry L 0 u.R) (i : Fin 3) {X : Finset Blk} (hX : IsPoly L 0 X)
    (hreg : ∃ A : Activity σ hσ (X.image (reflectBlock i)), A.toFun = u.R (X.image (reflectBlock i)))
    (φ : Sm) :
    let Y := X.image (reflectBlock i)
    averagedR M.P (restrictSmooth σ hσ Y) (u.R Y) (restrictSmooth σ hσ Y (reflectSmooth i φ)) =
      averagedR M.P (restrictSmooth σ hσ X) (u.R X) (restrictSmooth σ hσ X φ) := by
  exact averagedR_transform M u _ (M.measurePreserving_reflectSmooth i)
    (fun ζ φ => by ext z; rfl) (fun φ => hs.reflection X hX i _ _ (relatedFields_reflect i X φ)) hreg φ

open Classical in
private theorem bar_translate (a : Fin 3 → ℤ) {X : Finset Blk} (hX : X.Nonempty) (i : Fin 3) :
    bar (X.image (translateBlock a)) i = bar X i + a i := by
  have hinj : Function.Injective (translateBlock a) := (blockTranslation a).injective
  rw [bar, bar, card_image_of_injective X hinj,
    sum_image (f := fun x : Blk => (x.pos i : ℝ)) hinj.injOn]
  simp only [translateBlock, Pi.add_apply, Int.cast_add, sum_add_distrib, sum_const, nsmul_eq_mul]
  have hcard : (X.card : ℝ) ≠ 0 := by exact_mod_cast hX.card_ne_zero
  field_simp

open Classical in
/-- Translating a small polymer leaves each extraction coefficient invariant. -/
theorem stepRCoef_shift (M : FluctuationLaw D) (u : StepInput σ hσ)
    (hs : RemainderSymmetry L 0 u.R) (a : Fin 3 → ℤ) {X : Finset Blk} (hX : IsPoly L 0 X)
    (hreg : ∃ A : Activity σ hσ (X.image (translateBlock a)), A.toFun = u.R (X.image (translateBlock a)))
    (i : Fin 6) :
    stepRCoef L ε D.cov M.P u (X.image (translateBlock a)) i = stepRCoef L ε D.cov M.P u X i := by
  let Y := X.image (translateBlock a)
  let T := shiftSmooth (fun i => (a i : ℝ))
  have hline (f f' : Sm) (hf : T f = f') :
      (fun t : ℝ => averagedR M.P (restrictSmooth σ hσ Y) (u.R Y) (t • restrictSmooth σ hσ Y f')) =
      (fun t : ℝ => averagedR M.P (restrictSmooth σ hσ X) (u.R X) (t • restrictSmooth σ hσ X f)) := by
    funext t
    rw [← map_smul, ← map_smul]
    have hsmul : T (t • f) = t • f' := by rw [← hf]; ext z; rfl
    simpa only [T, hsmul] using averagedR_shift M u hs a hX hreg (t • f)
  have hone : T (cst 1) = cst 1 := by ext z; rfl
  have hcoord (ν : Fin 3) : T (crdF ν (bar X ν)) = crdF ν (bar Y ν) := by
    ext z
    change z ν - (a ν : ℝ) - bar X ν = z ν - bar Y ν
    rw [bar_translate a hX.1.1]
    ring
  have hboth (ν : Fin 3) : T (cst 1 + crdF ν (bar X ν)) = cst 1 + crdF ν (bar Y ν) := by
    rw [← hone, ← hcoord ν]
    ext z
    rfl
  have hzero := hline _ _ hone
  have hν (ν : Fin 3) := hline _ _ (hcoord ν)
  have hplus (ν : Fin 3) := hline _ _ (hboth ν)
  have hc : Y.card = X.card := card_image_of_injective X (blockTranslation a).injective
  change stepRCoef L ε D.cov M.P u Y i = _
  simp only [stepRCoef, extractR, ← map_add, remainderCoefficients, hc, hzero, hν, hplus]

open Classical in
/-- The extraction sums are independent of the fine block. -/
theorem sum_stepRCoef_shift (M : FluctuationLaw D) (u : StepInput σ hσ) (hL : 0 < L)
    (hs : RemainderSymmetry L 0 u.R)
    (hreg : ∀ X, IsPoly L 0 X → ∃ A : Activity σ hσ X, A.toFun = u.R X)
    {x : Blk} (hx : x.lev = 0) (i : Fin 6) :
    ∑ X ∈ sm L x, stepRCoef L ε D.cov M.P u X i =
      ∑ X ∈ sm L FSp.Δ₀, stepRCoef L ε D.cov M.P u X i := by
  have hx' : translateBlock x.pos FSp.Δ₀ = x := by
    ext j <;> simp [translateBlock, FSp.Δ₀, hx]
  have hsm := (sm_translate hL x.pos FSp.Δ₀).trans (congrArg (sm L) hx')
  rw [← hsm, sum_image]
  · refine sum_congr rfl fun X hX => ?_
    have hpoly : IsPoly L 0 X := ((mem_sm_iff hL).1 hX).1
    have hY : X.image (translateBlock x.pos) ∈ sm L x := hsm ▸ mem_image_of_mem _ hX
    have hYpoly := ((mem_sm_iff hL).1 hY).1
    rw [hx] at hYpoly
    exact stepRCoef_shift M u hs x.pos hpoly (hreg _ hYpoly) i
  · exact (image_injective (blockTranslation x.pos).injective).injOn


private theorem mixedJet_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} (hf : ContDiff ℝ 9 f) (p q : E) :
    let J := fun v : E => iteratedDeriv 2 (fun t : ℝ => f (t • v)) 0
    J (p + -q) - J p - J (-q) = -(J (p + q) - J p - J q) := by
  have hJ (v : E) : iteratedDeriv 2 (fun t : ℝ => f (t • v)) 0 =
      fderiv ℝ (fderiv ℝ f) 0 v v := by
    simpa only [zero_add, iteratedFDeriv_two_apply] using
      iteratedDeriv_affine hf 0 v (j := 2) (by decide)
  dsimp only
  simp only [hJ, map_add, map_neg, ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply]
  ring

open Classical in
private theorem bar_reflect (i : Fin 3) (X : Finset Blk) :
    bar (X.image (reflectBlock i)) i = -bar X i := by
  have hinj : Function.Injective (reflectBlock i) := (blockReflection i).injective
  rw [bar, bar, card_image_of_injective X hinj,
    sum_image (f := fun x : Blk => (x.pos i : ℝ)) hinj.injOn]
  simp [reflectBlock, sum_neg_distrib, neg_div]

private theorem remainderCoefficients_mixed (n : ℕ) (g m : ℂ) (ct : ℝ)
    (r₀ r₂ r₄ : ℂ) (v : Fin 3 → ℂ) (i : Fin 3) :
    remainderCoefficients n g m ct r₀ r₂ r₄ v (i.castAdd 3 + 2) =
      (Complex.exp ((n : ℂ) * (3 * g * (ct : ℂ) ^ 2 - m * ct)) / (n : ℂ)) * v i := by
  fin_cases i <;> rfl

open Classical in
/-- Reflecting coordinate i changes the sign of its mixed extraction coefficient. -/
theorem stepRCoef_reflect_mixed (M : FluctuationLaw D) (u : StepInput σ hσ)
    (hs : RemainderSymmetry L 0 u.R) (i : Fin 3) {X : Finset Blk} (hX : IsPoly L 0 X)
    (hreg : ∃ A : Activity σ hσ (X.image (reflectBlock i)), A.toFun = u.R (X.image (reflectBlock i)))
    (hc : ContDiff ℝ 9 (averagedR M.P (restrictSmooth σ hσ X) (u.R X))) :
    stepRCoef L ε D.cov M.P u (X.image (reflectBlock i)) (i.castAdd 3 + 2) =
      -stepRCoef L ε D.cov M.P u X (i.castAdd 3 + 2) := by
  let Y := X.image (reflectBlock i)
  let J (Z : Finset Blk) (f : Sm) := iteratedDeriv 2 (fun t : ℝ =>
    averagedR M.P (restrictSmooth σ hσ Z) (u.R Z) (t • restrictSmooth σ hσ Z f)) 0
  let f := crdF i (bar X i)
  let f' := crdF i (bar Y i)
  have hJ (g g' : Sm) (hg : reflectSmooth i g = g') : J Y g' = J X g := by
    unfold J
    congr 1
    funext t
    rw [← map_smul, ← map_smul]
    have hsmul : reflectSmooth i (t • g) = t • g' := by rw [← hg]; ext z; rfl
    simpa only [hsmul] using averagedR_reflect M u hs i hX hreg (t • g)
  have hconst : reflectSmooth i (cst 1) = cst 1 := by ext z; rfl
  have hreflect : reflectSmooth i (-f) = f' := by
    ext z
    change -((reflectE i z) i - bar X i) = z i - bar Y i
    simp [reflectE_apply, Y, bar_reflect, add_comm]
  have hadd : reflectSmooth i (cst 1 + -f) = cst 1 + f' := by
    rw [← hconst, ← hreflect]
    ext z
    rfl
  have hmix : J Y (cst 1 + f') - J Y (cst 1) - J Y f' = -(J X (cst 1 + f) - J X (cst 1) - J X f) := by
    rw [hJ _ _ hadd, hJ _ _ hconst, hJ _ _ hreflect]
    simpa only [J, ← map_add, ← map_neg] using mixedJet_neg hc
      (restrictSmooth σ hσ X (cst 1)) (restrictSmooth σ hσ X f)
  have hcard : Y.card = X.card := card_image_of_injective X (blockReflection i).injective
  change stepRCoef L ε D.cov M.P u Y _ = _
  simp only [stepRCoef, extractR, remainderCoefficients_mixed, hcard, ← map_add]
  change _ * ((J Y (cst 1 + f') - J Y (cst 1) - J Y f') / 2) =
    -(_ * ((J X (cst 1 + f) - J X (cst 1) - J X f) / 2))
  rw [hmix]
  ring

variable {K₀ Kᵥ Cₗ A Rmax κ κ' c γ γK gbar p δ η : ℝ} {M : FluctuationLaw D}

private theorem averagedR_contDiff (H : LocalEstimates K₁ K₀ Kᵥ Cₗ A κ κ' c γ γK
    σ L hσ ε gbar p D M) (hL : 1 ≤ L) (u : StepInput σ hσ)
    (hu : InStepRange L A Rmax κ c ε gbar δ η u) {X : Finset Blk} (hX : IsPoly L 0 X) :
    ContDiff ℝ 9 (averagedR M.P (restrictSmooth σ hσ X) (u.R X)) := by
  obtain ⟨K, hK⟩ := hu.regular X hX
  have hf := le_polymerNorm hL (by norm_num : (0 : ℝ) ≤ 0) hX
    (fun X => fieldNorm (activityRadius c gbar) κ (u.R X))
  have ht := le_polymerNorm hL (by norm_num : (0 : ℝ) ≤ 0) hX
    (fun X => zeroFieldNorm (referenceRadius L ε) (u.R X))
  rw [← hK] at hf ht
  have hft := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hf.trans hu.activity)
  have htt := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ht.trans hu.zeroActivity)
  have hn : zeroFieldNorm (referenceRadius L ε) K +
        ENNReal.ofReal (((referenceRadius L ε) / activityRadius c gbar) ^ 9) *
          fieldNorm (activityRadius c gbar) κ K ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨htt, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hft⟩
  rw [← hK]
  exact (H.taylorFluctuation 0 X hX K hn).2.1

open Classical in
/-- The mixed coefficient sums vanish by reflection about the center of the fine block. -/
theorem sum_stepRCoef_mixed_zero (H : LocalEstimates K₁ K₀ Kᵥ Cₗ A κ κ' c γ γK
    σ L hσ ε gbar p D M) (hL : 0 < L) (u : StepInput σ hσ)
    (hu : InStepRange L A Rmax κ c ε gbar δ η u) {x : Blk} (hx : x.lev = 0) (i : Fin 3) :
    ∑ X ∈ sm L x, stepRCoef L ε D.cov M.P u X (i.castAdd 3 + 2) = 0 := by
  rw [sum_stepRCoef_shift M u hL hu.symmetry hu.regular hx]
  have hzero : reflectBlock i FSp.Δ₀ = FSp.Δ₀ := by ext j <;> simp [reflectBlock, FSp.Δ₀]
  have hsm := (sm_reflect hL i FSp.Δ₀).trans (congrArg (sm L) hzero)
  let a (X : Finset Blk) := stepRCoef L ε D.cov M.P u X (i.castAdd 3 + 2)
  have hs : (∑ X ∈ sm L FSp.Δ₀, a X) = ∑ X ∈ sm L FSp.Δ₀, a (X.image (reflectBlock i)) := by
    nth_rw 1 [← hsm, sum_image]
    exact (image_injective (blockReflection i).injective).injOn
  have hneg : (∑ X ∈ sm L FSp.Δ₀, a (X.image (reflectBlock i))) = -(∑ X ∈ sm L FSp.Δ₀, a X) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun X hX => ?_
    have hpoly : IsPoly L 0 X := ((mem_sm_iff hL).1 hX).1
    have hY : X.image (reflectBlock i) ∈ sm L FSp.Δ₀ := hsm ▸ mem_image_of_mem _ hX
    exact stepRCoef_reflect_mixed M u hu.symmetry i hpoly (hu.regular _ ((mem_sm_iff hL).1 hY).1)
      (averagedR_contDiff H hL u hu hpoly)
  change (∑ X ∈ sm L FSp.Δ₀, a X) = 0
  linear_combination (1 / 2 : ℂ) * (hs.trans hneg)

/-- The actual B12 extraction changes the coarse potential to the potential with g' and μ'. -/
theorem potential_nextCouplings (H : LocalEstimates K₁ K₀ Kᵥ Cₗ A κ κ' c γ γK
    σ L hσ ε gbar p D M) (hL : Odd L) (u : StepInput σ hσ)
    (hu : InStepRange L A Rmax κ c ε gbar δ η u) {l : Blk} (hl : l.lev = 1) (φ : Field σ hσ {l}) :
    let gm := nextCouplings L (scalingDimension ε) D.cov u.g u.m (stepRCoef L ε D.cov M.P u)
    potential Set.univ gm.1 gm.2 ((D.Cp : E3 → ℝ) 0) φ =
      coarsePotential L ε D.cov u.g u.m φ - ∑ W ∈ sm L l, stepF₁ L ε D.cov M.P u W l φ := by
  have hlev (x : Blk) (hx : x ∈ kids L {l}) : x.lev = 0 := by
    have h := congrArg Blk.lev ((Bulk.kids_one hL hl).1 hx)
    simp only [up, hl] at h
    omega
  have hg : 3 - 4 * scalingDimension ε = ε := by unfold scalingDimension; ring
  have hm : 3 - 2 * scalingDimension ε = (3 + ε) / 2 := by unfold scalingDimension; ring
  simpa only [coarsePotential, stepF₁, hg, hm, CovarianceData.cov] using
    potential_nextCouplings_of_sums D hL hl φ u.g u.m (stepRCoef L ε D.cov M.P u)
      (fun x hx => sum_stepRCoef_shift M u hL.pos hu.symmetry hu.regular (hlev x hx) 0)
      (fun x hx => sum_stepRCoef_shift M u hL.pos hu.symmetry hu.regular (hlev x hx) 1)
      (fun x hx i => sum_stepRCoef_mixed_zero H hL.pos u hu (hlev x hx) i)

end ConformalPhi4.BMS
