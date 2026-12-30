import ConformalPhi4.BMS.QuadraticAlgebra
import ConformalPhi4.BMS.QuadraticLocal

/-! 逐细块的有限展开。抽取前每一项都带同一背景权。 -/
open MeasureTheory Finset Filter
namespace ConformalPhi4.BMS.Order.Interpolation.Quad
open Flow Flow.FC Tiling Classical QEstimate Moment Extraction
open private cb_unique from ConformalPhi4.BMSExtractionGeometry
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 6000
set_option Elab.async false
variable {σ L : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk} {K₁ ε : ℝ} {a b : Blk}
  {D : CovarianceData K₁ σ L ε} {M : FluctuationLaw D}

def block (ho : Odd L) (ε : ℝ) (φ : Field σ hσ Z) (ha : up (L := L) a ∈ Z) :=
  shrinkField ho (scalingDimension ε) (X := {a})
    (fun _ hy => (mem_singleton.mp hy).symm ▸ ha) φ

def K (ho : Odd L) (D : CovarianceData K₁ σ L ε) (u : StepInput σ hσ)
    (φ : Field σ hσ Z) (X : Finset Blk) : Sample := fun z ζ =>
  if h : ∀ x ∈ X, up (L := L) x ∈ Z then
    activity L ε D.cov (bareR u) z X (restrictSmooth σ hσ X ζ)
      (shrinkField ho (scalingDimension ε) h φ) else 0

def K₂ (ho : Odd L) (D : CovarianceData K₁ σ L ε) (u : StepInput σ hσ)
    (φ : Field σ hσ Z) (X : Finset Blk) (ζ : Sm) :=
  if h : ∀ x ∈ X, up (L := L) x ∈ Z then
    let ψ := shrinkField ho (scalingDimension ε) h φ
    localQ L 0 u.g D.cov.C u.w (restrictSmooth σ hσ X ζ + ψ) *
      Complex.exp (-potential Set.univ u.g u.m (ctAt L ε D.cov) ψ)
  else 0

def P (ho : Odd L) (D : CovarianceData K₁ σ L ε) (u : StepInput σ hσ)
    (φ : Field σ hσ Z) (a : Blk) : Sample := fun z ζ =>
  if h : up (L := L) a ∈ Z then single u.g u.m (D.cov.C 0) (ctAt L ε D.cov)
    z (restrictSmooth σ hσ {a} ζ) (block ho ε φ h) else 0

def P₁ (ho : Odd L) (D : CovarianceData K₁ σ L ε) (u : StepInput σ hσ)
    (φ : Field σ hσ Z) (a : Blk) (ζ : Sm) :=
  if h : up (L := L) a ∈ Z then
    fineWeight ho ε D.cov u.g u.m φ a * (-(u.g * (diff D .fourth (block ho ε φ h) ζ : ℂ)))
  else 0

def P₂ (ho : Odd L) (D : CovarianceData K₁ σ L ε) (u : StepInput σ hσ)
    (φ : Field σ hσ Z) (a : Blk) (ζ : Sm) :=
  if h : up (L := L) a ∈ Z then
    fineWeight ho ε D.cov u.g u.m φ a *
      ((u.g * (diff D .fourth (block ho ε φ h) ζ : ℂ))^2/2 -
        u.m * (diff D .square (block ho ε φ h) ζ : ℂ))
  else 0

variable (H : Params M) (u : StepInput σ hσ) (hg : 0 < u.g.re) (φ : Field σ hσ Z)
local notation "w" => fineWeight H.ho ε D.cov u.g u.m φ

include hg in
theorem expansion_K (X : Finset Blk) :
    Expansion M.P (K H.ho D u φ X) 0 (K₂ H.ho D u φ X) := by
  have := M.probability
  by_cases h : ∀ x ∈ X, up (L := L) x ∈ Z
  swap
  · unfold K K₂; simp only [dif_neg h]; exact Expansion.zero
  let ψ := shrinkField H.ho (scalingDimension ε) h φ
  have hq : Rich M.P (fun ζ => localQ L 0 u.g D.cov.C u.w (restrictSmooth σ hσ X ζ + ψ)) := by
    by_cases hp : IsPoly L 0 X
    · exact (q_moments H hp u.g u.w ψ).2
    · simp only [localQ,if_neg hp]; exact Rich.const _
  have hb : Rich M.P (K₂ H.ho D u φ X) := by
    unfold K₂; simp only [dif_pos h]
    exact hq.mul (Rich.const _)
  have hc := (hq.mul (exp_rich H hg u.m (D.cov.C 0) ψ)).sub hb
  have hh := Expansion.cubic (a := 0) (Rich.const _) hb hc (by simp)
  unfold K
  simp only [K₂,dif_pos h,activity,stepInputK,bareR,add_zero,Pi.zero_apply,mul_zero,zero_add,ψ] at hh ⊢
  exact hh

lemma cast_rich {f : Sm → ℝ} (h : Rich M.P f) : Rich M.P (fun ζ => (f ζ:ℂ)) :=
  h.mono (Complex.continuous_ofReal.comp_aestronglyMeasurable h.meas) (by simp)

include hg in
theorem expansion_P (a : Blk) :
    Expansion M.P (P H.ho D u φ a) (P₁ H.ho D u φ a) (P₂ H.ho D u φ a) := by
  have := M.probability
  by_cases h : up (L := L) a ∈ Z
  swap
  · unfold P P₁ P₂; simp only [dif_neg h]; exact Expansion.zero
  let ψ := block H.ho ε φ h
  have hd (j) := cast_rich (inc_int H j ψ).2
  have h₁ : Rich M.P (P₁ H.ho D u φ a) := by
    unfold P₁; simp only [dif_pos h]
    exact (Rich.const _).mul ((Rich.const _).mul (hd .fourth)).neg
  have h₂ : Rich M.P (P₂ H.ho D u φ a) := by
    unfold P₂; simp only [dif_pos h,div_eq_mul_inv]
    exact (Rich.const _).mul (((((Rich.const _).mul (hd .fourth)).pow 2).mul
      (Rich.const _)).sub ((Rich.const _).mul (hd .square)))
  have h₀ : (∫ ζ, P₁ H.ho D u φ a ζ ∂M.P) = 0 := by
    simp only [P₁,dif_pos h,integral_const_mul,integral_neg]
    erw [integral_complex_ofReal,diff_mean H]
    simp
  have hP : Rich M.P (fun ζ => localP u.g u.m (D.cov.C 0) (ctAt L ε D.cov)
      (restrictSmooth σ hσ {a} ζ) ψ) :=
    (exp_rich H hg u.m (D.cov.C 0) ψ).sub (Rich.const _)
  have hh := Expansion.cubic h₁ h₂ ((hP.sub h₁).sub h₂) h₀
  unfold P
  simp only [P₁,P₂,dif_pos h,single,diffV_eq D,zero_mul,zero_add,add_zero,fineWeight,ψ,block] at hh ⊢
  exact hh

lemma weight_subset (hu : ∀ x ∈ X, up (L := L) x ∈ Z) :
    Complex.exp (-potential Set.univ u.g u.m (ctAt L ε D.cov)
      (shrinkField H.ho (scalingDimension ε) hu φ)) = Extraction.wt w X := by
  rw [potential,← sum_neg_distrib,Complex.exp_sum,Extraction.wt,← prod_coe_sort X]
  refine prod_congr rfl fun x _ => ?_
  rw [fineWeight,dif_pos (hu _ x.property)]
  have hs : (univ : Finset (↥({x.val} : Finset Blk))) = {⟨_,mem_singleton_self x.val⟩} := by
    ext y; simp [Subtype.ext_iff,mem_singleton.mp y.property]
  simp only [potential,hs,sum_singleton,Set.univ_inter]
  congr 2
  refine setIntegral_congr_fun (cb_meas _) fun y hy => ?_
  rw [trace_shrinkField _ _ _ _ _ _ (cb_sub_cube hy),
    trace_shrinkField (X := {x.val}) H.ho _ _ φ ⟨_,mem_singleton_self x.val⟩ _ (cb_sub_cube hy)]

lemma weight_total (hz : IsPoly L 1 Z) :
    Extraction.wt w (kids L Z) =
      Complex.exp (-potential Set.univ (coupling L ε u.g)
        (((L:ℝ)^((3+ε)/2):ℝ)*u.m) (D.cov.Cp 0) φ) := by
  have h := uncovered_eq H.ho ε D.cov u.g u.m hz.2 (empty_subset (kids L Z)) φ
  have hs : scaledRegion L ∅ = ∅ := by simp [scaledRegion]
  rw [sdiff_empty,uncovered,hs,Set.sdiff_empty] at h
  refine Eq.trans ?_ (h.trans ?_)
  · exact prod_congr rfl fun x hx => by
      rw [fineWeight,dif_pos ((mem_kids H.ho (i := 0) hz.2).mp hx),singleWeight,dif_pos hx]
      rfl
  · unfold potential coupling
    simp only [Set.univ_inter]
    have he (x : Z) : blockRegion Z ∩ cb x.val = cb x.val :=
      Set.inter_eq_right.mpr (fun _ hm => Set.mem_iUnion₂.mpr ⟨_,x.property,hm⟩)
    simp only [he]

lemma avg_K (hz : IsPoly L 1 Z) (he : X.image (up (L := L)) = Z) :
    (∫ ζ, K₂ H.ho D u φ X ζ ∂M.P) = Extraction.wt w X * oldPart D u φ X := by
  have hu : ∀ x ∈ X, up (L := L) x ∈ Z := fun _ h => he ▸ mem_image_of_mem _ h
  simp only [K₂,dif_pos hu,integral_mul_const,weight_subset H u φ hu]
  rw [mul_comm]
  refine congrArg (Extraction.wt w X * ·) ?_
  by_cases hp : IsPoly L 0 X
  · rw [q_mean H hp]
    refine setIntegral_congr_fun (tX_meas X) fun z hz' => ?_
    obtain ⟨a,ha,b,hb,hx,hy,_⟩ := hz'
    simp only [density,shrink_val H.ho ε hz hu φ hp ha hx,shrink_val H.ho ε hz hu φ hp hb hy]
  · simp only [localQ,if_neg hp,integral_zero]
    symm
    refine integral_eq_zero_of_ae ((ae_restrict_mem (tX_meas X)).mono fun z hm => ?_)
    have hn : 1 ≤ euclideanLength (delta z) :=
      le_of_not_gt fun h => hp (touch H.hl (level hz he) hm h)
    have hzero (p) : u.w.rep p (WithLp.toLp 2 (delta z)) = 0 := u.w.rep_support p hn
    simp only [density,hzero,mul_zero,zero_mul,sub_zero,Pi.zero_apply]

lemma block_eq (hz : IsPoly L 1 Z) (ha : up (L := L) a ∈ Z) :
    Set.EqOn (fieldValue (block H.ho ε φ ha)) (background L ε φ) (cb a) :=
  fun _ hx => shrink_val H.ho ε hz _ φ (singleton_poly L a) (mem_singleton_self a) hx

lemma avg_single (hz : IsPoly L 1 Z) (ha : up (L := L) a ∈ Z) :
    (∫ ζ, P₂ H.ho D u φ a ζ ∂M.P) = w a * newPart D u φ {a} := by
  have := M.probability
  let ψ := block H.ho ε φ ha
  have hp := (pair_mean H u.g ψ ψ _ (block_eq H φ hz ha) (block_eq H φ hz ha)).2
  have hd (j) := cast_rich (inc_int H j ψ).2
  have h₁ := (((Rich.const u.g).mul (hd .fourth)).pow 2).int.div_const (2:ℂ)
  have h₂ := (hd .square).int.const_mul u.m
  simp only [P₂,dif_pos ha,integral_const_mul,newPart,single_region,← hp]
  erw [integral_sub h₁ h₂,integral_const_mul,integral_complex_ofReal,diff_mean H]
  simp only [Complex.ofReal_zero,mul_zero,sub_zero]
  rw [← integral_complex_ofReal,← integral_const_mul (u.g^2)]
  refine congrArg (w a * ·) (integral_congr_ae (ae_of_all _ fun ζ => ?_))
  dsimp only [ψ]
  push_cast; ring

lemma avg_pair (hz : IsPoly L 1 Z) (ha : up (L := L) a ∈ Z) (hb : up (L := L) b ∈ Z)
    (hn : a ≠ b) :
    (∫ ζ, P₁ H.ho D u φ a ζ * P₁ H.ho D u φ b ζ ∂M.P) =
      Extraction.wt w {a,b} * newPart D u φ {a,b} := by
  have ha' := block_eq H φ hz ha
  have hb' := block_eq H φ hz hb
  obtain ⟨hi,he⟩ := pair_mean H u.g _ _ _ ha' hb'
  obtain ⟨hj,hf⟩ := pair_mean H u.g _ _ _ hb' ha'
  have hd : Disjoint (rect a b) (rect b a) := by
    refine Set.disjoint_left.mpr fun z h k => hn ?_
    have hlev := Nat.succ.inj (hz.2 _ ha)
    have hlev' := Nat.succ.inj (hz.2 _ hb)
    exact cb_unique (hlev.trans hlev'.symm) h.1 k.1
  rw [newPart,double_region _ _ hn,setIntegral_union hd ((cb_meas _).prod (cb_meas _)) hi hj,
    ← he,← hf,Extraction.wt,prod_pair hn]
  have hi' := (((inc_int H .fourth (block H.ho ε φ ha)).2.mul
    (inc_int H .fourth (block H.ho ε φ hb)).2).int.div_const 2)
  have hj' := (((inc_int H .fourth (block H.ho ε φ hb)).2.mul
    (inc_int H .fourth (block H.ho ε φ ha)).2).int.div_const 2)
  rw [← mul_add,← Complex.ofReal_add,← integral_add hi' hj',← integral_complex_ofReal,
    ← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  simp only [P₁,dif_pos ha,dif_pos hb]
  push_cast; ring

include hg in
theorem avg_right (hz : IsPoly L 1 Z) (he : X.image (up (L := L)) = Z) :
    Lead (fun z => ∫ ζ, ∏ a ∈ X, P H.ho D u φ a z ζ ∂M.P)
      (Extraction.wt w X * newPart D u φ X) := by
  have := M.probability
  have hu : ∀ a ∈ X, up (L := L) a ∈ Z := fun _ h => he ▸ mem_image_of_mem _ h
  have hne := card_pos.mpr (image_nonempty.mp (he.symm ▸ hz.1.1))
  by_cases h₁ : X.card = 1
  · obtain ⟨a,rfl⟩ := card_eq_one.mp h₁
    simp only [prod_singleton,Extraction.wt]
    rw [← avg_single H u φ hz (hu a (by simp))]
    exact (expansion_P H u hg φ a).average
  by_cases h₂ : X.card = 2
  · obtain ⟨a,b,hn,rfl⟩ := card_eq_two.mp h₂
    simp only [prod_pair hn]
    rw [← avg_pair H u φ hz (hu a (by simp)) (hu b (by simp)) hn]
    exact (expansion_P H u hg φ a).pair (expansion_P H u hg φ b)
  have h₃ : 3 ≤ X.card := by omega
  simp only [newPart,tX_empty h₃,setIntegral_empty,mul_zero]
  exact Expansion.many X h₃ fun a _ => expansion_P H u hg φ a

end
end ConformalPhi4.BMS.Order.Interpolation.Quad
