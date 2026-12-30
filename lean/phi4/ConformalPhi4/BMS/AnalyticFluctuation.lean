import ConformalPhi4.BMS.AnalyticProduct

/-! 涨落步的复参数可微性。不要求粗目标为聚合物：
抽取公式在归并前要评价许多中间块集。 -/

open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Order.Line
open Flow Flow.FC Tiling Classical Joint Polymer Reblock Extraction
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
variable {n σ L : ℕ} {hσ : 2 ≤ σ} {Z : Finset Blk}
    {K₁ K Kᵥ C A κ κ' c G ε d δ η α : ℝ}
    {D : CovarianceData K₁ σ L ε} {M : FluctuationLaw D}
    {u v : StepInput σ hσ} {U : Set ℂ}

private lemma fluct_prod (hl : 1 ≤ L) {S : Finset Label} (hok : Ok (Tch L) S) (κ α : ℝ)
    (ζ : Sm) :
    ∏ i ∈ S, fluctReg κ α (restrictSmooth σ hσ (site i) ζ) =
      fluctReg κ α (restrictSmooth σ hσ (occ S) ζ) := by
  let z := restrictSmooth σ hσ (occ S) ζ
  let w := fun x => regBlock κ z x * massBlock α z x
  have he {X : Finset Blk} (h : X ⊆ occ S) :
      fluctReg κ α (restrictSmooth σ hσ X ζ) = ∏ x ∈ X, w x := by
    change fluctReg κ α (restrictField h z) = _
    rw [fluctReg,reg_restrict,mass_restrict]
    exact (prod_mul_distrib).symm
  rw [he (Subset.refl _)]
  refine (prod_congr rfl (fun i hi => he (subset_site hi))).trans ?_
  rw [← prod_biUnion (site_disjoint hl hok),sites]

private lemma avg_diff {S : Finset Label} (hl : 1 ≤ L) (hok : Ok (Tch L) S)
    (f : Label → ℂ → Sm → ℂ) (h : ∀ i ∈ S, Controlled U σ hσ (site i) κ α (f i))
    {P : Measure Sm} (hi : Integrable (fun ζ => fluctReg (3*κ) α
      (restrictSmooth σ hσ (occ S) ζ)) P)
    (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) :
    DifferentiableAt ℂ (fun t => ∫ ζ, ∏ i ∈ S, f i t ζ ∂P) z := by
  choose! b hb hb' using fun i (hi : i ∈ S) => (h i hi).2.2
  refine integral_diff (f := fun t ζ => ∏ i ∈ S, f i t ζ) hU hz
    (fun ζ => Differentiable.fun_finsetProd fun i hi => (h i hi).1 ζ)
    (fun t ht => Finset.measurable_prod _ fun i hi => (h i hi).2.1 t ht)
    (hi.const_mul (∏ i ∈ S, b i)) ?_
  intro t ht ζ
  rw [norm_prod,← fluct_prod hl hok,← prod_mul_distrib]
  exact prod_le_prod (fun _ _ => norm_nonneg _) fun i hi => hb' i hi t ht ζ

theorem fluct_diff (hl : Odd L) (hZ : ∀ x ∈ Z, x.lev = 1)
    {k : ℂ → Finset Blk → Sm → ℂ} {p : ℂ → Blk → Sm → ℂ}
    {b : ℂ → Blk → ℂ} {P : Measure Sm}
    (hk : ∀ X, Controlled U σ hσ X κ α (fun t => k t X))
    (hp : ∀ x, Controlled U σ hσ {x} κ α (fun t => p t x))
    (hi : ∀ Y, (∀ x ∈ Y, x.lev = 0) → Integrable (fun ζ =>
      fluctReg (3*κ) α (restrictSmooth σ hσ Y ζ)) P)
    (hU : IsOpen U) {z : ℂ} (hz : z ∈ U)
    (hb : ∀ x, DifferentiableAt ℂ (fun t => b t x) z)
    (X : Finset Blk) :
    DifferentiableAt ℂ (fun t => fluctStep L P (kids L (nb Z)) (b t) (k t) (p t) X) z := by
  let Λ := kids L (nb Z)
  let f : Label → ℂ → Sm → ℂ := Sum.elim (fun Y t => k t Y) (fun x t => p t x)
  have h (i : Label) : Controlled U σ hσ (site i) κ α (f i) := by
    cases i
    · exact hk _
    · exact hp _
  unfold fluctStep 𝒮 Extraction.act
  refine DifferentiableAt.fun_sum fun S hS => ?_
  have hs : S ⊆ (polys Λ).disjSum Λ := mem_powerset.mp (mem_filter.mp (mem_filter.mp hS).1).1
  unfold wgt
  by_cases ho : Ok (Tch L) S
  swap
  · simp only [if_neg ho]
    exact differentiableAt_const _
  have hY : ∀ x ∈ occ S, x.lev = 0 := by
    intro x hx
    apply kids_level hl (i := 0) (nb_lev hZ)
    rcases mem_union.mp hx with h₁|h₂
    · obtain ⟨Y,hy,hx⟩ := mem_U.mp h₁
      exact (mem_polys.mp (inl_mem_disjSum.mp (hs (mem_toLeft.mp hy)))).1 hx
    · exact inr_mem_disjSum.mp (hs (mem_toRight.mp h₂))
  have he (t : ℂ) (ζ : Sm) :
      (∏ Y ∈ S.toLeft, k t Y ζ) * (∏ x ∈ S.toRight, p t x ζ) = ∏ i ∈ S, f i t ζ := by
    conv_rhs => arg 1; rw [← toLeft_disjSum_toRight (u := S)]
    rw [prod_disjSum]
    rfl
  simp only [if_pos ho,Pi.mul_apply,Finset.prod_apply,he]
  exact (avg_diff hl.pos ho f (fun i _ => h i) (hi _ hY) hU hz).mul
    (DifferentiableAt.fun_finsetProd fun i _ => hb i)

theorem concrete_diff (hn : 9 ≤ n) (hs : 4 ≤ σ) (hl : Odd L)
    (h₁ : 0 < K₁) (hk : 0 < κ) (hk' : κ' ∈ Set.Ioc 0 κ)
    (hb : 10*κ ≤ GaussianSquare.budget K₁ σ)
    (ha : 0 < A) (hC : 0 < C) (hc : 0 < c) (hd : d ∈ Set.Ioc (0:ℝ) 1) (he : 0 < ε)
    (H : LocalEstimates n K₁ K Kᵥ C A κ κ' c (1/8) G σ L hσ ε d 0 D M)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/6) (hU : IsOpen U)
    (hu : ∀ z ∈ U, InStepRange n L A A κ c ε d δ η (affineInput u v z))
    (hz : IsPoly L 1 Z) (φ : Field σ hσ Z) {z : ℂ} (hw : z ∈ U) :
    DifferentiableAt ℂ (fun t => concreteK L hl (scalingDimension ε)
      D.cov M.P id (affineInput u v t) Z φ) z := by
  let Δ := scalingDimension ε
  let α := fluctuationStrength L ε κ'
  have hα : 0 ≤ α := mul_nonneg hk'.1.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  let ct := ctAt L ε D.cov
  let fine := fun x : Blk => up (L := L) x ∈ Z
  let pull := fun (x : Blk) (hx : fine x) => shrinkField hl Δ (X := {x})
    (fun _ hy => (mem_singleton.mp hy).symm ▸ hx) φ
  let w := fun t x => if hx : fine x then Complex.exp
    (-potential Set.univ (affineInput u v t).g (affineInput u v t).m ct (pull x hx)) else 1
  let k := fun t X (ζ : Sm) => if hx : ∀ x ∈ X, fine x then
    stepInputK L 0 D.cov.C (affineInput u v t) X (restrictSmooth σ hσ X ζ + shrinkField hl Δ hx φ)
    else 0
  let p := fun t x (ζ : Sm) => if hx : fine x then
    localP (affineInput u v t).g (affineInput u v t).m (D.cov.C 0) ct
      (restrictSmooth σ hσ {x} ζ) (pull x hx) else 0
  have hct : -(2*scalingDimension ε) = -(3-ε)/2 := by unfold scalingDimension; ring
  let F := fun t W l => if h : l ∈ Z then stepF₀ L ε D.cov M.P (affineInput u v t) W l +
    stepF₁ L ε D.cov M.P (affineInput u v t) W l (restrictField (singleton_subset_iff.mpr h) φ)
    else 0
  let E := fun t l => ∑ W ∈ sm L l, stepF₀ L ε D.cov M.P (affineInput u v t) W l
  let Λ := kids L (nb Z)
  have hstep (t) : concreteK L hl Δ D.cov M.P id (affineInput u v t) Z φ =
      finiteStep L M.P (nb Z) (w t) (k t) (p t) (F t) (E t) Z := by
    simp only [concreteK,if_pos hz,F,E,w,k,p,ct,ctAt,stepF₀,stepF₁,Δ,hct,
      show (3-4*scalingDimension ε) = ε by unfold scalingDimension; ring]
    rfl
  have hw' (x) : DifferentiableAt ℂ (fun t => w t x) z := by
    by_cases hx : fine x
    · simp only [w,dif_pos hx,affineInput]
      exact (potential_parameter _ _ _ _ (by fun_prop) (by fun_prop)).neg.cexp
    · simp only [w,dif_neg hx]
      exact differentiableAt_const _
  have hk'₁ (X) : Controlled U σ hσ X κ α (fun t => k t X) := by
    by_cases hx : ∀ x ∈ X, fine x
    swap
    · simp only [k,dif_neg hx]
      exact controlled_zero ..
    simp only [k,dif_pos hx]
    by_cases hp : IsPoly L 0 X
    · exact k_controlled hs hl.pos hk ha hC hd H hδ' hu hα hp _
    · refine ⟨fun ζ => ?_,fun t ht => ?_,0,le_rfl,fun t ht ζ => ?_⟩
      · simp only [stepInputK,localQ,if_neg hp,zero_mul,zero_add,affineInput]
        fun_prop
      · simp only [stepInputK_supported D.cov.C (hu t ht).support X hp]
        exact measurable_const
      · simp only [stepInputK_supported D.cov.C (hu t ht).support X hp,norm_zero,zero_mul,le_refl]
  have hp' (x) : Controlled U σ hσ {x} κ α (fun t => p t x) := by
    by_cases hx : fine x
    · simp only [p,dif_pos hx]
      exact p_controlled hs hk hC hd H hδ hδ' hu x _
    · simp only [p,dif_neg hx]
      exact controlled_zero ..
  have hi (Y : Finset Blk) (hy : ∀ x ∈ Y, x.lev = 0) :
      Integrable (fun ζ => fluctReg (3*κ) α (restrictSmooth σ hσ Y ζ)) M.P :=
    (regulator_bound h₁ (by positivity : 0 < 3*κ) (by linarith)
      (show κ' ∈ Set.Ioc 0 (3*κ) from ⟨hk'.1,by linarith [hk'.2]⟩)
      hl.pos he M hy (0 : Field σ hσ Y)).2.1
  rw [funext hstep]
  have hΛ : Λ.image (up (L := L)) = nb Z := by
    exact image_kids hl (i := 0) (nb_lev hz.2)
  have eq (t) : finiteStep L M.P (nb Z) (w t) (k t) (p t) (F t) (E t) Z =
      extractStep L (nb Z) (blockedWeight L Λ (w t)) (fluctStep L M.P Λ (w t) (k t) (p t))
        (F t) (E t) Z := by
    unfold finiteStep extractStep
    dsimp only
    rw [show (kids L (nb Z)).image (up (L := L)) = nb Z from hΛ]
  simp_rw [eq]
  refine extract_diff L (nb Z) (fun t => blockedWeight L Λ (w t))
    (fun t => fluctStep L M.P Λ (w t) (k t) (p t)) F E Z ?_
    (fluct_diff hl hz.2 hk'₁ hp' hi hU hw hw') ?_ ?_
  · intro i
    exact DifferentiableAt.fun_finsetProd fun x _ => hw' x
  · intro W l
    by_cases h : l ∈ Z
    · simp only [F,dif_pos h]
      exact (vacuum_diff hn hl hc hd.1 H hU hu W l hw).add
        (counter_diff hn hl hc hd.1 H hU hu W _ hw)
    · simp only [F,dif_neg h]
      exact differentiableAt_const _
  · intro i
    exact DifferentiableAt.fun_sum fun W _ => vacuum_diff hn hl hc hd.1 H hU hu W i hw

end
end ConformalPhi4.BMS.Order.Line
