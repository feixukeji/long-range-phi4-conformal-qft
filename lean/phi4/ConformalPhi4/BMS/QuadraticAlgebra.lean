import ConformalPhi4.BMS.QuadraticInt
import ConformalPhi4.BMS.Schwarz
import ConformalPhi4.ConnStep
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! 有限多项式积分和抽取的二阶代数。`Expansion` 在积分前记录前两项，
`Lead` 在积分后记录除以参数平方的可微延拓。 -/
open MeasureTheory Filter Topology Finset Asymptotics
namespace ConformalPhi4.BMS.Order.Interpolation
open Flow Flow.FC Tiling Classical Polymer Cluster Extraction
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 5000
set_option Elab.async false

def Lead (f : ℂ → ℂ) (b : ℂ) : Prop :=
  ∃ g : ℂ → ℂ, DifferentiableAt ℂ g 0 ∧ g 0 = b ∧ ∀ z, f z = z^2*g z

namespace Lead
variable {f g : ℂ → ℂ} {a b : ℂ}

lemma vanish (h : Lead f b) : Vanish 2 (fun z => f z - z^2*b) := by
  obtain ⟨w,hw,rfl,he⟩ := h
  have ho := (isBigO_refl (fun z : ℂ => z^2) (𝓝 0)).mul hw.isBigO_sub
  simp only [sub_zero,← pow_succ] at ho
  exact ho.congr (fun z => by rw [he,mul_sub]) (fun _ => rfl)

lemma zero : Lead (fun _ => 0) 0 := ⟨fun _ => 0,differentiableAt_const _,rfl,by simp⟩

lemma cubic (a b : ℂ) : Lead (fun z => z^2*a + z^3*b) a :=
  ⟨fun z => a+z*b,by fun_prop,by simp,fun _ => by ring⟩

lemma data (h : Lead f a) : DifferentiableAt ℂ f 0 ∧ f 0 = 0 := by
  obtain ⟨w,hw,_,he⟩ := h
  rw [funext he]; exact ⟨(differentiableAt_id.pow 2).mul hw,by simp⟩

lemma add (h : Lead f a) (k : Lead g b) : Lead (fun z => f z + g z) (a+b) := by
  obtain ⟨w,hw,rfl,he⟩ := h
  obtain ⟨v,hv,rfl,hd⟩ := k
  exact ⟨_,hw.add hv,rfl,fun z => by simp only [he,hd,Pi.add_apply,mul_add]⟩

lemma sub (h : Lead f a) (k : Lead g b) : Lead (fun z => f z - g z) (a-b) := by
  obtain ⟨w,hw,rfl,he⟩ := h
  obtain ⟨v,hv,rfl,hd⟩ := k
  exact ⟨_,hw.sub hv,rfl,fun z => by simp only [he,hd,Pi.sub_apply,mul_sub]⟩

lemma times (h : Lead f a) (k : DifferentiableAt ℂ g 0) :
    Lead (fun z => f z * g z) (a*g 0) := by
  obtain ⟨w,hw,rfl,he⟩ := h
  exact ⟨_,hw.mul k,rfl,fun z => by simp only [he,Pi.mul_apply,mul_assoc]⟩

lemma left (h : Lead f a) (k : DifferentiableAt ℂ g 0) :
    Lead (fun z => g z * f z) (g 0*a) := by simpa only [mul_comm] using h.times k

lemma exp (h : Lead f a) : Lead (fun z => Complex.exp (f z)-1) a := by
  let T := dslope Complex.exp 0
  have ht : Differentiable ℂ T :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope (by simp : Set.univ ∈ 𝓝 (0:ℂ))).mpr
      Complex.differentiable_exp.differentiableOn)
  have he : (fun z => Complex.exp (f z) - 1) = fun z => f z * T (f z) := by
    funext z
    simpa only [sub_zero,smul_eq_mul,Complex.exp_zero] using (sub_smul_dslope Complex.exp 0 (f z)).symm
  rw [he]
  have hk := h.times ((ht _).comp 0 h.data.1)
  simpa only [Function.comp_apply,h.data.2,show T 0 = 1 by simp [T,dslope_same],mul_one] using hk

variable {ι : Type} {F : ι → ℂ → ℂ} {B : ι → ℂ}

lemma sum (S : Finset ι) (H : ∀ i ∈ S, Lead (F i) (B i)) :
    Lead (fun z => ∑ i ∈ S, F i z) (∑ i ∈ S, B i) := by
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (H _ (mem_insert_self ..)).add (ih fun j hj => H _ (mem_insert_of_mem hj))

lemma prod (S : Finset ι) (hs : S.Nonempty) (H : ∀ i ∈ S, Lead (F i) (B i)) :
    Lead (fun z => ∏ i ∈ S, F i z) (if S.card = 1 then ∑ i ∈ S, B i else 0) := by
  induction S using Finset.induction_on with
  | empty => simp at hs
  | @insert i S hi ih =>
    obtain rfl|hne := S.eq_empty_or_nonempty
    · simpa using H i (mem_insert_self ..)
    have hn : (insert i S).card ≠ 1 := by rw [card_insert_of_notMem hi]; have := card_pos.mpr hne; omega
    have h := (ih hne fun j hj => H j (mem_insert_of_mem hj)).data
    simp only [prod_insert hi,if_neg hn]
    simpa only [h.2,mul_zero] using (H _ (mem_insert_self ..)).times h.1
end Lead

abbrev Sample := ℂ → Sm → ℂ

/-- Finite sums of random monomials, with no degree bound shared between families. -/
inductive FinitePoly (μ : Measure Sm) : Sample → Prop
  | term (n : ℕ) {a : Sm → ℂ} (h : Rich μ a) : FinitePoly μ (fun z ζ => z^n*a ζ)
  | add {f g} (h : FinitePoly μ f) (k : FinitePoly μ g) : FinitePoly μ (fun z ζ => f z ζ + g z ζ)

namespace FinitePoly
variable {μ : Measure Sm} {f g : Sample}
lemma fixed {a : Sm → ℂ} (h : Rich μ a) : FinitePoly μ (fun _ => a) := by
  simpa using term 0 h

lemma mul (h : FinitePoly μ f) (k : FinitePoly μ g) : FinitePoly μ (fun z ζ => f z ζ * g z ζ) := by
  induction h with
  | @term n a ha =>
    induction k with
    | term m hb =>
      simp only [mul_mul_mul_comm (_^n) (a _),← pow_add]
      exact term _ (ha.mul hb)
    | add _ _ h k => simp only [mul_add]; exact h.add k
  | add _ _ h k => simp only [add_mul]; exact h.add k

lemma eval [IsFiniteMeasure μ] (h : FinitePoly μ f) (z : ℂ) : Rich μ (f z) := by
  induction h with
  | term n ha => exact (Rich.const _).mul ha
  | add _ _ h k => exact h.add k

theorem integral_polynomial [IsFiniteMeasure μ] (h : FinitePoly μ f) :
    ∃ p : Polynomial ℂ, ∀ z, (∫ ζ, f z ζ ∂μ) = p.eval z := by
  induction h with
  | @term n a ha =>
    exact ⟨Polynomial.X^n * Polynomial.C (∫ ζ, a ζ ∂μ),fun z => by
      rw [integral_const_mul,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C]⟩
  | add hf hg h k =>
    obtain ⟨p,hp⟩ := h
    obtain ⟨q,hq⟩ := k
    exact ⟨p+q,fun z => by rw [integral_add (hf.eval z).int (hg.eval z).int,hp,hq,Polynomial.eval_add]⟩

lemma average [IsFiniteMeasure μ] (h : FinitePoly μ f) :
    Differentiable ℂ (fun z => ∫ ζ, f z ζ ∂μ) := by
  obtain ⟨p,hp⟩ := h.integral_polynomial
  simp_rw [hp]
  exact p.differentiable

lemma prod [IsFiniteMeasure μ] {ι : Type} (S : Finset ι) {F : ι → Sample}
    (h : ∀ i ∈ S, FinitePoly μ (F i)) : FinitePoly μ (fun z ζ => ∏ i ∈ S, F i z ζ) := by
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty]; exact fixed (Rich.const _)
  | @insert i S hi ih =>
    simp only [prod_insert hi]
    exact (h _ (mem_insert_self ..)).mul (ih fun j hj => h _ (mem_insert_of_mem hj))
end FinitePoly

structure Expansion (μ : Measure Sm) (f : Sample) (a b : Sm → ℂ) : Prop where
  first : Rich μ a
  second : Rich μ b
  centered : (∫ ζ, a ζ ∂μ) = 0
  tail : ∃ g : Sample, FinitePoly μ g ∧ ∀ z ζ, f z ζ = z*a ζ + z^2*(b ζ + z*g z ζ)

namespace Expansion
variable {μ : Measure Sm} [IsProbabilityMeasure μ] {f g : Sample} {a b c d : Sm → ℂ}
omit [IsProbabilityMeasure μ] in
lemma cubic (ha : Rich μ a) (hb : Rich μ b) (hc : Rich μ c) (he : (∫ ζ, a ζ ∂μ) = 0) :
    Expansion μ (fun z ζ => z*a ζ + z^2*b ζ + z^3*c ζ) a b :=
  ⟨ha,hb,he,_,FinitePoly.fixed hc,fun _ _ => by ring⟩

lemma zero : Expansion μ (fun _ _ => 0) 0 0 :=
  ⟨Rich.const _,Rich.const _,by simp,_,FinitePoly.fixed (Rich.const 0),by simp⟩

theorem integral_expansion (h : Expansion μ f a b) :
    ∃ p : Polynomial ℂ, ∀ z, (∫ ζ, f z ζ ∂μ) = z^2*((∫ ζ, b ζ ∂μ) + z*p.eval z) := by
  obtain ⟨w,hw,he⟩ := h.tail
  obtain ⟨p,hp⟩ := hw.integral_polynomial
  refine ⟨p,fun z => ?_⟩
  simp_rw [he]
  erw [integral_add (h.first.int.const_mul z)
    ((h.second.int.add ((hw.eval z).int.const_mul z)).const_mul (z^2)),
    integral_const_mul,integral_const_mul,integral_add h.second.int ((hw.eval z).int.const_mul _),
    integral_const_mul,h.centered,mul_zero,zero_add,hp]

theorem average (h : Expansion μ f a b) :
    Lead (fun z => ∫ ζ, f z ζ ∂μ) (∫ ζ, b ζ ∂μ) := by
  obtain ⟨p,hp⟩ := h.integral_expansion
  exact ⟨fun z => (∫ ζ, b ζ ∂μ) + z*p.eval z,
    (differentiableAt_const _).add (differentiableAt_id.mul (p.differentiable 0)),by simp,hp⟩

lemma factor (h : Expansion μ f a b) : ∃ t : Sample, FinitePoly μ t ∧ t 0 = a ∧
    ∀ z ζ, f z ζ = z * t z ζ := by
  obtain ⟨w,hw,he⟩ := h.tail
  have hz : FinitePoly μ (fun z _ => z) := by simpa using FinitePoly.term 1 (Rich.const (μ := μ) (1:ℂ))
  refine ⟨_,(FinitePoly.fixed h.first).add (hz.mul ((FinitePoly.fixed h.second).add (hz.mul hw))),
    by simp,fun z ζ => ?_⟩
  rw [he]; ring

lemma polynomial (h : Expansion μ f a b) : FinitePoly μ f := by
  obtain ⟨t,ht,_,he⟩ := h.factor
  have hz : FinitePoly μ (fun z _ => z) := by simpa using FinitePoly.term 1 (Rich.const (μ := μ) (1:ℂ))
  rw [show f = fun z ζ => z * t z ζ from funext fun z => funext (he z)]
  exact hz.mul ht

theorem pair (h : Expansion μ f a b) (k : Expansion μ g c d) :
    Lead (fun z => ∫ ζ, f z ζ * g z ζ ∂μ) (∫ ζ, a ζ * c ζ ∂μ) := by
  obtain ⟨v,hv,rfl,he⟩ := h.factor
  obtain ⟨w,hw,rfl,hf⟩ := k.factor
  refine ⟨_,(hv.mul hw).average 0,rfl,fun z => ?_⟩
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun ζ => by dsimp; rw [he,hf]; ring)

theorem many {ι : Type} {F : ι → Sample} {A B : ι → Sm → ℂ} (S : Finset ι)
    (hn : 3 ≤ S.card) (H : ∀ i ∈ S, Expansion μ (F i) (A i) (B i)) :
    Lead (fun z => ∫ ζ, ∏ i ∈ S, F i z ζ ∂μ) 0 := by
  choose! t ht _ he using fun i hi => (H i hi).factor
  have hd := (FinitePoly.prod S ht).average
  refine ⟨fun z => z^(S.card-2)*(∫ ζ, ∏ i ∈ S, t i z ζ ∂μ),
    (differentiableAt_id.pow _).mul (hd 0),by dsimp; rw [zero_pow (by omega),zero_mul],fun z => ?_⟩
  rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega : 2 ≤ S.card),← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  dsimp only
  rw [prod_congr rfl (fun i hi => he i hi z ζ),prod_mul_distrib,prod_const]
end Expansion

namespace Lead
variable {ι : Type} [DecidableEq ι]

lemma sum_subset {S T : Finset ι} (h : T ⊆ S) {F : ι → ℂ → ℂ} {b : ι → ℂ}
    (hi : ∀ i ∈ T, Lead (F i) (b i))
    (ho : ∀ i ∈ S, i ∉ T → Lead (F i) 0) :
    Lead (fun z => ∑ i ∈ S, F i z) (∑ i ∈ T, b i) := by
  let a i := if i ∈ T then b i else 0
  have he : ∑ i ∈ T, b i = ∑ i ∈ S, a i := by
    rw [← Finset.sum_subset h (fun i _ hn => show a i = 0 from if_neg hn)]
    exact sum_congr rfl fun _ hi => (if_pos hi).symm
  rw [he]
  refine Lead.sum S fun i his => ?_
  by_cases hh : i ∈ T
  · rw [show a i = b i from if_pos hh]; exact hi i hh
  · rw [show a i = 0 from if_neg hh]; exact ho i his hh

lemma regroup (T : Blk → Blk → Prop) (s : ι → Finset Blk) (S : Finset ι)
    (Y : Finset Blk) {F : ℂ → Finset ι → ℂ} (b : ι → ℂ)
    (h₁ : ∀ i ∈ S, s i = Y → Lead (fun z => F z {i}) (b i))
    (hm : ∀ A ⊆ S, Conn (tch T s) A → supp s A = Y → A.card ≠ 1 →
      Lead (fun z => F z A) 0) :
    Lead (fun z => act T s S (F z) Y) (∑ i ∈ S.filter (fun i => s i = Y), b i) := by
  let I := (S.powerset.filter (Conn (tch T s))).filter (fun A => supp s A = Y)
  let J := S.filter (fun i => s i = Y)
  let a (A : Finset ι) := ∑ i ∈ A, b i
  have hsub : J.image (fun i => ({i} : Finset ι)) ⊆ I := by
    intro A hA
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hA
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
      (singleton_subset_iff.mpr (mem_filter.mp hi).1),Step.conn_singleton _ _⟩,
      by rw [supp,singleton_biUnion]; exact (mem_filter.mp hi).2⟩
  have he : (∑ i ∈ J, b i) = ∑ A ∈ J.image (fun i => ({i} : Finset ι)), a A := by
    rw [sum_image (fun _ _ _ _ e => singleton_injective e)]; simp [a]
  rw [he]
  refine sum_subset hsub (F := fun A z => F z A) ?_ ?_
  · intro A hA
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hA
    simpa only [a,sum_singleton] using h₁ i (mem_filter.mp hi).1 (mem_filter.mp hi).2
  · intro A hA hn
    obtain ⟨hA,he⟩ := mem_filter.mp hA
    obtain ⟨hA,hc⟩ := mem_filter.mp hA
    refine hm A (mem_powerset.mp hA) hc he fun h => ?_
    obtain ⟨i,rfl⟩ := card_eq_one.mp h
    rw [supp,singleton_biUnion] at he
    exact hn (mem_image.mpr ⟨i,mem_filter.mpr
      ⟨singleton_subset_iff.mp (mem_powerset.mp hA),he⟩,rfl⟩)

end Lead

namespace Quad
variable {L : ℕ} {Z Λ : Finset Blk} {K : ℂ → Finset Blk → ℂ}
  {F : ℂ → Finset Blk → Blk → ℂ} {E : ℂ → Blk → ℂ}
  {k : Finset Blk → ℂ} {f : Finset Blk → Blk → ℂ}

lemma exp_prod {A : Blk → ℂ → ℂ} {a : Blk → ℂ} (X : Finset Blk)
    (h : ∀ i, Lead (A i) (a i)) :
    Lead (fun z => (∏ i ∈ X, Complex.exp (A i z)) - 1) (∑ i ∈ X, a i) := by
  simp_rw [← Complex.exp_sum]
  exact (Lead.sum X (fun i _ => h i)).exp

private def ep (F : ℂ → Finset Blk → Blk → ℂ) (z : ℂ) (W : Finset Blk) (i : Blk) :=
  Complex.exp (F z W i)
private def em (F : ℂ → Finset Blk → Blk → ℂ) (z : ℂ) (W : Finset Blk) (i : Blk) :=
  Complex.exp (-F z W i)

lemma jp (T : Blk → Blk → Prop) (S : Finset (Finset Blk))
    (hF : ∀ W i, Lead (fun z => F z W i) (f W i)) (Y : Finset Blk) :
    Lead (fun z => Jp T (ep F z) S Y) (if Y ∈ S then ∑ i ∈ Y, f Y i else 0) := by
  let A := fun W z => Extraction.wt (ep F z W) W - 1
  let b := fun W => ∑ i ∈ W, f W i
  have h (W) : Lead (A W) (b W) := exp_prod W (hF W)
  have he : (∑ W ∈ S.filter (fun W => id W = Y), b W) =
      (if Y ∈ S then ∑ i ∈ Y, f Y i else 0) := by rw [sum_filter]; simp [b]
  rw [← he]
  refine Lead.regroup T id S Y (F := fun z U => ∏ W ∈ U, A W z) b ?_ ?_
  · intro i _ _; simp only [prod_singleton]; exact h _
  · intro U _ hc _ hn
    simpa only [if_neg hn] using Lead.prod U hc.1 (fun W _ => h W)

theorem extract_lead (L : ℕ) (w : Blk → ℂ)
    (hK : ∀ Y, Lead (fun z => K z Y) (k Y))
    (hF : ∀ W i, Lead (fun z => F z W i) (f W i))
    (hE : ∀ i, DifferentiableAt ℂ (fun z => E z i) 0 ∧ E 0 i = 0)
    (hz : Z ∈ polys Λ) :
    Lead (fun z => extractStep L Λ w (K z) (F z) (E z) Z)
      (k Z - Extraction.wt w Z * (if Z ∈ SmA L Λ then ∑ i ∈ Z, f Z i else 0)) := by
  let S := SmA L Λ
  let T := Tch L
  let c Y := k Y - Extraction.wt w Y * (if Y ∈ S then ∑ i ∈ Y, f Y i else 0)
  have kt (Y) : Lead (fun z => Kt T w (K z) (ep F z) S Y) (c Y) :=
    (hK Y).sub ((jp T S hF Y).left (differentiableAt_const _))
  let b := Sum.elim c (fun _ : Finset Blk => (0:ℂ))
  have he : (∑ i ∈ ((polys Λ).disjSum S).filter (fun i => Sum.elim id id i = Z), b i) =
      c Z := by
    have hmem : Sum.inl Z ∈ ((polys Λ).disjSum S).filter (fun i => Sum.elim id id i = Z) :=
      mem_filter.mpr ⟨inl_mem_disjSum.mpr hz,rfl⟩
    rw [sum_eq_single_of_mem _ hmem]
    · rfl
    · rintro (X|W) hi hn
      · exact (hn (congrArg Sum.inl (show X = Z from (mem_filter.mp hi).2))).elim
      · rfl
  let v z := ∏ i ∈ Z, Complex.exp (E z i)
  have hv : DifferentiableAt ℂ v 0 :=
    DifferentiableAt.fun_finsetProd fun i _ => (hE i).1.cexp
  have hv0 : v 0 = 1 := prod_eq_one fun i _ => by rw [(hE i).2,Complex.exp_zero]
  suffices h : Lead (fun z => extr T Λ w (K z) (ep F z) (em F z) S Z) (c Z) by
    have hu := h.left (hv.inv (hv0.trans_ne one_ne_zero))
    simpa only [Pi.inv_apply,hv0,inv_one,one_mul] using! hu
  rw [← he]
  refine Lead.regroup T (Sum.elim id id) ((polys Λ).disjSum S) Z
    (F := fun z => Extraction.term T w (K z) (ep F z) (em F z) S) b ?_ ?_
  · rintro (X|W) _ _
    · let Y : Finset (Finset Blk ⊕ Finset Blk) := {.inl X}
      have h₁ : Y.toLeft = {X} := by ext; simp [Y]
      have h₂ : Y.toRight = ∅ := by ext; simp [Y]
      have hV : Valid T Y := by
        rw [Valid,h₁,h₂]
        exact ⟨fun _ ha _ hb hn => (hn ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim,
          fun _ h => (notMem_empty _ h).elim⟩
      have h₃ : supp (Sum.elim id id) Y \ U {X} = ∅ := by simp [Y,supp,U]
      dsimp only [Y] at hV h₁ h₂ h₃
      simp only [Extraction.term,if_pos hV,h₁,h₂,h₃,prod_empty,prod_singleton,Extraction.wt,one_mul,mul_one]
      exact kt X
    · let Y : Finset (Finset Blk ⊕ Finset Blk) := {.inr W}
      have hV : ¬ Valid T Y := by
        intro h
        have h₁ : Y.toLeft = ∅ := by ext; simp [Y]
        exact h.2 W (mem_toRight.mpr (mem_singleton_self _)) (by simp [h₁,U,Apart])
      dsimp only [Y] at hV
      simp only [Extraction.term,if_neg hV]
      exact Lead.zero
  · intro Y _ hy _ hn
    by_cases hV : Valid T Y
    swap
    · simp only [Extraction.term,if_neg hV]; exact Lead.zero
    let D := U Y.toLeft
    let A := fun z => Sum.elim (Kt T w (K z) (ep F z) S)
      (fun W => Extraction.wt (em F z W) (W \ D) - 1)
    let a := Sum.elim c (fun W => ∑ i ∈ W \ D, -f W i)
    have hi (i) : Lead (fun z => A z i) (a i) := by
      cases i with
      | inl X => exact kt X
      | inr W =>
        refine exp_prod (A := fun i z => -F z W i) (a := fun i => -f W i) (W \ D) (fun i => ?_)
        simpa only [zero_sub] using Lead.zero.sub (hF W i)
    have h := Lead.prod Y hy.1 (fun i _ => hi i)
    rw [if_neg hn] at h
    have split (g : Finset Blk ⊕ Finset Blk → ℂ) :
        (∏ i ∈ Y, g i) = (∏ X ∈ Y.toLeft, g (.inl X)) * (∏ W ∈ Y.toRight, g (.inr W)) := by
      conv_lhs => rw [← toLeft_disjSum_toRight (u := Y)]
      exact prod_disjSum ..
    simp only [split] at h
    have hd : DifferentiableAt ℂ
        (fun z => Extraction.wt (newW w (ep F z) S) (supp (Sum.elim id id) Y \ D)) 0 :=
      DifferentiableAt.fun_finsetProd fun i _ => (differentiableAt_const _).mul
        (DifferentiableAt.fun_finsetProd fun W _ => (hF W i).data.1.cexp)
    simp only [Extraction.term,if_pos hV,mul_assoc]
    simpa only [mul_zero] using! h.left hd
end Quad

end
end ConformalPhi4.BMS.Order.Interpolation
