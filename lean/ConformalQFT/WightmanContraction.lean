import ConformalQFT.WightmanWord

/-! A map of a bounded total family with a formal adjoint on the same
family acts by contraction. Taking a supremum over all such maps
handles arbitrary null relations, including a null starting vector. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace ComplexConjugate
namespace ConformalQFT.Spacetime.Wick
open Spectral
noncomputable section
set_option maxHeartbeats 950000
variable {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def AdjointPair (V : ι → H) (a b : ι → ι) : Prop :=
  ∀ x y, ⟪V (a x),V y⟫_ℂ = ⟪V x,V (b y)⟫_ℂ

lemma AdjointPair.reverse {V : ι → H} {a b : ι → ι} (h : AdjointPair V a b) :
    AdjointPair V b a := by
  intro x y
  rw [← inner_conj_symm,← h,inner_conj_symm]

lemma adjoint_contraction {V : ι → H} (hb : ∀ x, ‖V x‖ ≤ 1) {a b : ι → ι}
    (h : AdjointPair V a b) (n : ℕ) (x : Fin n → ι) (c : Fin n → ℂ) :
    ‖∑ i, c i • V (a (x i))‖ ≤ ‖∑ i, c i • V (x i)‖ := by
  let W (f : ι → ι) := ∑ i, c i • V (f (x i))
  let M := {r : ℝ | ∃ f g, AdjointPair V f g ∧ r = ‖W f‖}
  have hm : BddAbove M := by
    refine ⟨∑ i, ‖c i‖,?_⟩
    rintro _ ⟨f,_,_,rfl⟩
    refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb _)
  have hm₀ : ‖W id‖ ∈ M := ⟨id,id,fun _ _ => rfl,rfl⟩
  have hp := (norm_nonneg _).trans (le_csSup hm hm₀)
  have hsq : sSup M ≤ Real.sqrt (‖W id‖ * sSup M) := by
    refine csSup_le ⟨_,hm₀⟩ ?_
    rintro _ ⟨f,g,hfg,rfl⟩
    have ht : AdjointPair V (g ∘ f) (g ∘ f) := fun i j =>
      (hfg.reverse (f i) j).trans (hfg i (f j))
    have he : ⟪W f,W f⟫_ℂ = ⟪W id,W (g ∘ f)⟫_ℂ := by
      simp only [W,id_eq,Function.comp_apply,sum_inner,inner_sum,inner_smul_left,
        inner_smul_right,show ∀ i j, ⟪V (f i),V (f j)⟫_ℂ = ⟪V i,V (g (f j))⟫_ℂ from
          fun i j => hfg i (f j)]
    apply Real.le_sqrt_of_sq_le
    have hh := congrArg norm he
    rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm] at hh
    exact hh.trans_le ((norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left
      (le_csSup hm (show ‖W (g ∘ f)‖ ∈ M from ⟨_,_,ht,rfl⟩)) (norm_nonneg _)))
  have hs : sSup M ≤ ‖W id‖ := by
    by_contra! hh
    have he := pow_le_pow_left₀ hp hsq 2
    rw [Real.sq_sqrt (mul_nonneg (norm_nonneg _) hp),sq] at he
    exact (mul_lt_mul_of_pos_right hh ((norm_nonneg _).trans_lt hh)).not_ge he
  exact (le_csSup hm (show ‖W a‖ ∈ M from ⟨a,b,h,rfl⟩)).trans hs

variable {ν : Law} [IsProbabilityMeasure ν] {V : Word → H}

lemma RealizesWords.operator [CompleteSpace H] (hv : RealizesWords ν V) {a b : Word → Word}
    (h : AdjointPair V a b) :
    ∃ T : Op H, ‖T‖ ≤ 1 ∧ ∀ u, T (V u) = V (a u) :=
  extend_contraction V (V ∘ a) hv.1 (adjoint_contraction hv.bound h)

omit [IsProbabilityMeasure ν] in
lemma RealizesWords.ext (hv : RealizesWords ν V) {T S : Op H}
    (he : ∀ u, T (V u) = S (V u)) : T = S :=
  ContinuousLinearMap.ext_on hv.1 (by rintro _ ⟨u,rfl⟩; exact he u)

omit [IsProbabilityMeasure ν] in
lemma RealizesWords.ext_vec (hv : RealizesWords ν V) {x y : H}
    (he : ∀ u, ⟪x,V u⟫_ℂ = ⟪y,V u⟫_ℂ) : x = y := by
  have h : innerSL ℂ x = innerSL ℂ y :=
    ContinuousLinearMap.ext_on hv.1 (by rintro _ ⟨u,rfl⟩; exact he u)
  exact ext_inner_right ℂ fun z => DFunLike.congr_fun h z

omit [IsProbabilityMeasure ν] in
lemma RealizesWords.adjoint [CompleteSpace H] (hv : RealizesWords ν V) {a b : Word → Word}
    (h : AdjointPair V a b) {T S : Op H} (ht : ∀ u, T (V u) = V (a u))
    (hs : ∀ u, S (V u) = V (b u)) : star T = S := by
  refine hv.ext fun i => hv.ext_vec fun j => ?_
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,ht,hs]
  exact (h.reverse i j).symm

lemma strong_at {V : ι → H} (hv : Dense (Submodule.span ℂ (range V) : Set H))
    {X : Type} {l : Filter X} {T : X → Op H} {S : Op H} (hs : ‖S‖ ≤ 1)
    (ht : ∀ᶠ x in l, ‖T x‖ ≤ 1)
    (h : ∀ i, Tendsto (fun x => T x (V i)) l (𝓝 (S (V i)))) (v : H) :
    Tendsto (fun x => T x v) l (𝓝 (S v)) := by
  have he (w : H) (hw : w ∈ Submodule.span ℂ (range V)) :
      Tendsto (fun x => T x w) l (𝓝 (S w)) := by
    induction hw using Submodule.span_induction with
    | mem _ hw => obtain ⟨i,rfl⟩ := hw; exact h i
    | zero => simp only [map_zero]; exact tendsto_const_nhds
    | add _ _ _ _ h₁ h₂ => simp only [map_add]; exact h₁.add h₂
    | smul _ _ _ h₁ => simp only [map_smul]; exact h₁.const_smul _
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hε' : 0 < ε/3 := by positivity
  obtain ⟨w,hw,hw'⟩ := hv.exists_dist_lt v hε'
  have hb (A : Op H) (ha : ‖A‖ ≤ 1) : dist (A v) (A w) < ε/3 := by
    rw [dist_eq_norm,← map_sub]
    exact (A.le_opNorm _).trans_lt ((mul_le_of_le_one_left (norm_nonneg _) ha).trans_lt
      (by rwa [← dist_eq_norm]))
  filter_upwards [ht,Metric.tendsto_nhds.mp (he w hw) _ hε'] with x hx hx'
  exact (dist_triangle4 _ (T x w) (S w) _).trans_lt
    (by linarith [hb _ hx,hb _ hs,dist_comm (S w) (S v)])

end
end ConformalQFT.Spacetime.Wick
