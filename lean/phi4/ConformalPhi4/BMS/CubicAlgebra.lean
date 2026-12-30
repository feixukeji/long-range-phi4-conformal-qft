import ConformalPhi4.BMS.Interpolation
import ConformalPhi4.BMS.Schwarz
import ConformalPhi4.ConnStep
import Mathlib.Analysis.Complex.RemovableSingularity

/-! 比较两条复路径。只记录共同的常数项与差的三次系数；
差除以 `z³` 后保留在原点的可微性。 -/
open MeasureTheory Finset Filter Topology Asymptotics
namespace ConformalPhi4.BMS.Order.Interpolation.Cubic
open Flow Flow.FC Tiling Classical Polymer Cluster Extraction
noncomputable section
set_option maxHeartbeats 800000

structure Pair (f g : ℂ → ℂ) (a b : ℂ) : Prop where
  left : DifferentiableAt ℂ f 0
  right : DifferentiableAt ℂ g 0
  fst : f 0 = a
  snd : g 0 = a
  gap : ∃ w : ℂ → ℂ, DifferentiableAt ℂ w 0 ∧ w 0 = b ∧
    ∀ᶠ z in 𝓝 0, f z - g z = z^3 * w z

namespace Pair
variable {f g u v : ℂ → ℂ} {a b c d : ℂ}

lemma vanish (h : Pair f g a b) : Vanish 3 (fun z => f z - g z - z^3*b) := by
  obtain ⟨w,hw,hb,he⟩ := h.gap
  have ho := (isBigO_refl (fun z : ℂ => z^3) (𝓝 0)).mul hw.isBigO_sub
  simp only [sub_zero,← pow_succ,hb] at ho
  exact ho.congr' (he.mono fun z hz => by simp only [hz,mul_sub]) EventuallyEq.rfl

lemma const (a : ℂ) : Pair (fun _ => a) (fun _ => a) a 0 :=
  ⟨differentiableAt_const _,differentiableAt_const _,rfl,rfl,
    fun _ => 0,differentiableAt_const _,rfl,by simp⟩

lemma add (h : Pair f g a b) (k : Pair u v c d) :
    Pair (fun z => f z + u z) (fun z => g z + v z) (a+c) (b+d) := by
  obtain ⟨w,hw,hb,he⟩ := h.gap
  obtain ⟨w',hw',hd,he'⟩ := k.gap
  refine ⟨h.left.add k.left,h.right.add k.right,by rw [h.fst,k.fst],by rw [h.snd,k.snd],
    _,hw.add hw',by simp [hb,hd],?_⟩
  filter_upwards [he,he'] with z hz hz'
  simp only [Pi.add_apply,mul_add,← hz,← hz']; ring

lemma sub (h : Pair f g a b) (k : Pair u v c d) :
    Pair (fun z => f z - u z) (fun z => g z - v z) (a-c) (b-d) := by
  obtain ⟨w,hw,hb,he⟩ := h.gap
  obtain ⟨w',hw',hd,he'⟩ := k.gap
  refine ⟨h.left.sub k.left,h.right.sub k.right,by rw [h.fst,k.fst],by rw [h.snd,k.snd],
    _,hw.sub hw',by simp [hb,hd],?_⟩
  filter_upwards [he,he'] with z hz hz'
  simp only [Pi.sub_apply,mul_sub,← hz,← hz']; ring

lemma mul (h : Pair f g a b) (k : Pair u v c d) :
    Pair (fun z => f z * u z) (fun z => g z * v z) (a*c) (b*c+a*d) := by
  obtain ⟨w,hw,hb,he⟩ := h.gap
  obtain ⟨w',hw',hd,he'⟩ := k.gap
  refine ⟨h.left.mul k.left,h.right.mul k.right,by rw [h.fst,k.fst],by rw [h.snd,k.snd],
    fun z => w z * u z + g z * w' z,(hw.mul k.left).add (h.right.mul hw'),
    by simp only [hb,hd,k.fst,h.snd],?_⟩
  filter_upwards [he,he'] with z hz hz'
  linear_combination u z * hz + g z * hz'

lemma neg (h : Pair f g a b) : Pair (fun z => -f z) (fun z => -g z) (-a) (-b) := by
  simpa only [zero_sub] using (const 0).sub h

lemma exp (h : Pair f g a b) :
    Pair (fun z => Complex.exp (f z)) (fun z => Complex.exp (g z))
      (Complex.exp a) (Complex.exp a * b) := by
  obtain ⟨w,hw,hb,he⟩ := h.gap
  let T := dslope Complex.exp 0
  have ht : Differentiable ℂ T :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope (by simp : Set.univ ∈ 𝓝 (0:ℂ))).mpr
      Complex.differentiable_exp.differentiableOn)
  have ht0 : T 0 = 1 := by simp [T,dslope_same]
  refine ⟨h.left.cexp,h.right.cexp,by rw [h.fst],by rw [h.snd],
    fun z => Complex.exp (g z) * w z * T (f z-g z),
    (h.right.cexp.mul hw).mul ((ht _).comp 0 (h.left.sub h.right)),
    by simp only [h.fst,h.snd,sub_self,ht0,hb,mul_one],?_⟩
  filter_upwards [he] with z hz
  have ht' : (f z-g z) * T (f z-g z) = Complex.exp (f z-g z) - 1 := by
    simpa only [sub_zero,smul_eq_mul,Complex.exp_zero] using
      sub_smul_dslope Complex.exp 0 (f z-g z)
  calc
    _ = Complex.exp (g z) * (Complex.exp (f z-g z) - 1) := by
      rw [mul_sub,← Complex.exp_add,add_sub_cancel,mul_one]
    _ = _ := by rw [← ht',hz]; ring

lemma exp0 (h : Pair f g 0 b) :
    Pair (fun z => Complex.exp (f z)) (fun z => Complex.exp (g z)) 1 b := by
  simpa only [Complex.exp_zero,one_mul] using h.exp

lemma inv1 (h : Pair f g 1 b) :
    Pair (fun z => (f z)⁻¹) (fun z => (g z)⁻¹) 1 (-b) := by
  obtain ⟨w,hw,hb,he⟩ := h.gap
  have hf : f 0 ≠ 0 := h.fst.trans_ne one_ne_zero
  have hg : g 0 ≠ 0 := h.snd.trans_ne one_ne_zero
  refine ⟨h.left.inv hf,h.right.inv hg,by simp [h.fst],by simp [h.snd],
    fun z => -w z / (f z*g z),hw.neg.div (h.left.mul h.right) (mul_ne_zero hf hg),
    by simp [h.fst,h.snd,hb],?_⟩
  filter_upwards [he,h.left.continuousAt.eventually_ne hf,h.right.continuousAt.eventually_ne hg]
    with z hz hz₁ hz₂
  field_simp
  linear_combination -hz

variable {ι : Type} {F G : ι → ℂ → ℂ} {A B : ι → ℂ}

lemma sum (S : Finset ι) (H : ∀ i ∈ S, Pair (F i) (G i) (A i) (B i)) :
    Pair (fun z => ∑ i ∈ S, F i z) (fun z => ∑ i ∈ S, G i z)
      (∑ i ∈ S, A i) (∑ i ∈ S, B i) := by
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const 0
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (H _ (mem_insert_self ..)).add (ih fun j hj => H j (mem_insert_of_mem hj))

lemma sum0 (S : Finset ι) (H : ∀ i ∈ S, Pair (F i) (G i) 0 (B i)) :
    Pair (fun z => ∑ i ∈ S, F i z) (fun z => ∑ i ∈ S, G i z) 0 (∑ i ∈ S, B i) := by
  simpa only [sum_const_zero] using sum (A := fun _ => 0) S H

lemma prod1 (S : Finset ι) (H : ∀ i ∈ S, Pair (F i) (G i) 1 (B i)) :
    Pair (fun z => ∏ i ∈ S, F i z) (fun z => ∏ i ∈ S, G i z) 1 (∑ i ∈ S, B i) := by
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty,sum_empty]; exact const 1
  | @insert i S hi ih =>
    simp only [prod_insert hi,sum_insert hi]
    simpa only [one_mul,mul_one] using
      (H _ (mem_insert_self ..)).mul (ih fun j hj => H j (mem_insert_of_mem hj))

lemma prod0 (S : Finset ι) (hS : S.Nonempty) (H : ∀ i ∈ S, Pair (F i) (G i) 0 (B i)) :
    Pair (fun z => ∏ i ∈ S, F i z) (fun z => ∏ i ∈ S, G i z) 0
      (if S.card = 1 then ∑ i ∈ S, B i else 0) := by
  induction S using Finset.induction_on with
  | empty => simp at hS
  | @insert i S hi ih =>
    obtain rfl|hne := S.eq_empty_or_nonempty
    · simpa using H i (mem_insert_self ..)
    have hne' : (insert i S).card ≠ 1 := by rw [card_insert_of_notMem hi]; have := card_pos.mpr hne; omega
    simp only [prod_insert hi,if_neg hne']
    simpa only [mul_zero,zero_mul,add_zero] using (H _ (mem_insert_self ..)).mul
      (ih hne fun j hj => H j (mem_insert_of_mem hj))

end Pair

/-- 对支集归并，若非单元族的三阶差系数都为零，只剩单元族的和。 -/
lemma regroup {ι : Type} [DecidableEq ι] (T : Blk → Blk → Prop) (s : ι → Finset Blk)
    (S : Finset ι) (Z : Finset Blk) {F G : ℂ → Finset ι → ℂ} (b : ι → ℂ)
    (h₁ : ∀ i ∈ S, s i = Z → Pair (fun z => F z {i}) (fun z => G z {i}) 0 (b i))
    (hm : ∀ Y ⊆ S, Conn (tch T s) Y → supp s Y = Z → Y.card ≠ 1 →
      Pair (fun z => F z Y) (fun z => G z Y) 0 0) :
    Pair (fun z => act T s S (F z) Z) (fun z => act T s S (G z) Z) 0
      (∑ i ∈ S.filter (fun i => s i = Z), b i) := by
  let I := (S.powerset.filter (Conn (tch T s))).filter (fun Y => supp s Y = Z)
  let J := S.filter (fun i => s i = Z)
  let a (Y : Finset ι) := if Y.card = 1 then ∑ i ∈ Y, b i else 0
  have he : (∑ Y ∈ I, a Y) = ∑ i ∈ J, b i := by
    have hsub : J.image (fun i => ({i} : Finset ι)) ⊆ I := by
      intro Y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
        (singleton_subset_iff.mpr (mem_filter.mp hi).1),Step.conn_singleton _ _⟩,
        by rw [supp,singleton_biUnion]; exact (mem_filter.mp hi).2⟩
    rw [← sum_subset hsub, sum_image (fun _ _ _ _ e => singleton_injective e)]
    · simp [a]
    intro Y hy hY
    have hn : Y.card ≠ 1 := by
      intro ht
      obtain ⟨i,rfl⟩ := card_eq_one.mp ht
      obtain ⟨hy,hs⟩ := mem_filter.mp hy
      rw [supp,singleton_biUnion] at hs
      exact hY (mem_image.mpr ⟨i,mem_filter.mpr
        ⟨singleton_subset_iff.mp (mem_powerset.mp (mem_filter.mp hy).1),hs⟩,rfl⟩)
    exact if_neg hn
  rw [← he]
  refine Pair.sum0 (F := fun Y z => F z Y) (G := fun Y z => G z Y) I fun Y hy => ?_
  obtain ⟨hy,hs⟩ := mem_filter.mp hy
  obtain ⟨hy,hc⟩ := mem_filter.mp hy
  by_cases ht : Y.card = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp ht
    rw [supp,singleton_biUnion] at hs
    simpa only [a,card_singleton,if_true,sum_singleton] using
      h₁ i (singleton_subset_iff.mp (mem_powerset.mp hy)) hs
  · simp only [a,if_neg ht]
    exact hm Y (mem_powerset.mp hy) hc hs ht

end
end ConformalPhi4.BMS.Order.Interpolation.Cubic
