import ConformalPhi4.WardUncovered

/-! Locality of a complex fluctuation, including intermediate sets
which are disconnected. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 650000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {y : Blk} {X Y Z : Finset Blk} {p : ℝ}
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

theorem extractStep_local (L : ℕ) (A : Finset Blk) (v : Blk → ℂ)
    {S S' : Finset Blk → ℂ} (F : Finset Blk → Blk → ℂ) (E : Blk → ℂ)
    (hs : ∀ Y ⊆ Z, S Y = S' Y) :
    extractStep L A v S F E Z = extractStep L A v S' F E Z := by
  unfold extractStep
  refine congrArg (_ * ·) (act_local (fun _ => Iff.rfl) (fun _ _ _ => rfl)
    (fun C _ _ hC _ => ?_))
  rw [Extraction.term,Extraction.term]
  split_ifs
  · rw [prod_congr (rfl : C.toLeft = C.toLeft) (g := fun Y => Kt (Tch L) v S'
      (fun W l => Complex.exp (F W l)) (SmA L A) Y) (fun Y hY => by
        rw [Kt,Kt,hs Y (hC _ (mem_toLeft.mp hY))])]
  · rfl

def fineWeight (ho : Odd L) (e : ℝ) (D : Cov) (g m : ℂ) (φ : Field σ hσ Z) (x : Blk) :=
  if hx : up (L := L) x ∈ Z then
    Complex.exp (-potential Set.univ g m (ctAt L e D)
      (shrinkField ho (scalingDimension e) (X := {x}) (fun _ hy => (mem_singleton.mp hy).symm ▸ hx) φ))
  else 1

theorem blocked_fineWeight (ho : Odd L) (e : ℝ) (D : Cov) (g m : ℂ)
    (hz : ∀ x ∈ Z, x.lev = 1) (φ : Field σ hσ Z) :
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


def fineActivity (ho : Odd L) (e : ℝ) (K : ∀ X, Activity σ hσ X) (φ : Field σ hσ Z)
    (X : Finset Blk) (ζ : Sm) :=
  if hx : ∀ x ∈ X, up (L := L) x ∈ Z then
    K X (restrictSmooth σ hσ X ζ + shrinkField ho (scalingDimension e) hx φ) else 0

def fineDifference (ho : Odd L) (e : ℝ) (D : Cov) (g m : ℂ) (φ : Field σ hσ Z)
    (x : Blk) (ζ : Sm) :=
  if hx : up (L := L) x ∈ Z then
    localP g m (D.C 0) (ctAt L e D) (restrictSmooth σ hσ {x} ζ)
      (shrinkField ho (scalingDimension e) (X := {x}) (fun _ hy => (mem_singleton.mp hy).symm ▸ hx) φ)
  else 0

theorem fluctuation_inside (ho : Odd L) (e : ℝ) (D : Cov) (μ : Measure Sm)
    (g m : ℂ) (hz : IsPoly L 1 Z) (φ : Field σ hσ Z)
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

theorem StepLine.finite_output (T : StepLine M ho u K w y)
    (hs : SupportedOnPolymers L 0 (fun X => K X)) (hw : SupportedOnPolymers L 0 (fun X => w X))
    (z : ℂ) (hz : IsPoly L 1 Z) (φ : Field σ hσ Z) :
    let F₀ := stepF₀ L e D.cov M.P u
    let F₁ := stepF₁ L e D.cov M.P u
    T.output z Z φ =
      finiteStep L M.P (nb Z) (fineWeight ho e D.cov u.g u.m φ)
        (fineActivity ho e (perturb K w z) φ) (fineDifference ho e D.cov u.g u.m φ)
        (fun W l => if hl : l ∈ Z then F₀ W l + F₁ W l (restrictField (singleton_subset_iff.mpr hl) φ)
          else 0) (fun l => ∑ W ∈ sm L l, F₀ W l) Z := by
  intro F₀ F₁
  rw [output,extractBackground,extractionFor,if_pos hz,finiteStep]
  rw [image_kids ho (i := 0) (nb_lev hz.2),blocked_fineWeight ho e D.cov u.g u.m hz.2 φ]
  symm
  refine extractStep_local _ _ _ _ _ fun X hx => ?_
  rw [dif_pos hx,congrFun (T.formula z) X]
  exact fluctuation_inside ho e D.cov M.P _ _ hz φ T.localP (perturb_supported hs hw z) hx

end
end ConformalPhi4.BMS
