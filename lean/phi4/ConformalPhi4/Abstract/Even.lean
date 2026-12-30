import ConformalPhi4.Abstract.Mode
open MeasureTheory Filter Topology
open scoped SchwartzMap RealInnerProductSpace
noncomputable section
namespace ConformalPhi4.Abstract
set_option maxHeartbeats 800000

open Dichotomy OneStep

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {a b d h θ : ℝ} {T : ℕ → Module.End ℝ (ℝ × ℝ × X)}

namespace TwoStep
variable (t : TwoStep T a b d h) (p : Gap a (2*b) h θ) (q : Gap b (d+h) (2*h) θ)
include t p q

lemma first : OneStep T a (2*b) h where
  coeff i v := (t.quad i v).trans (mul_le_mul_of_nonneg_left (norm_snd_le _)
    (by have := p.pos; positivity))
  rest i v := by
    have hb := q.pos
    have hh := p.hn
    have hx : |v.2.1| ≤ ‖v.2‖ := by simpa using norm_fst_le v.2
    have hy := norm_snd_le v.2
    rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs]
    constructor
    · have tri : |(T i v).2.1| ≤ |(T i v).2.1 - b*v.2.1| + |b*v.2.1| := by
        simpa using abs_add_le ((T i v).2.1 - b*v.2.1) (b*v.2.1)
      rw [abs_mul,abs_of_pos hb] at tri
      linarith only [tri,t.quart i v,mul_le_mul_of_nonneg_left hx hb.le,
        mul_le_mul_of_nonneg_left hy hb.le,mul_nonneg hb.le (norm_nonneg v.2),
        mul_nonneg hh (abs_nonneg v.1)]
    · have hd : d ≤ b/8 := by linarith [q.fast]
      have hh' : h ≤ b/8 := by nlinarith [q.tiny,q.small]
      linarith only [t.rest i v,mul_le_mul hd hy (norm_nonneg _) (by positivity),
        mul_le_mul hh' hx (abs_nonneg _) (by positivity),mul_nonneg hb.le (norm_nonneg v.2)]

def graph (n : ℕ) := ((t.first p q).shift n).lift p

def reduced (n : ℕ) : Module.End ℝ (ℝ × X) :=
  LinearMap.snd ℝ ℝ (ℝ × X) ∘ₗ T n ∘ₗ t.graph p q n

include p
lemma isometry (n : ℕ) (x : ℝ × X) : ‖t.graph p q n x‖ = ‖x‖ :=
  ((t.first p q).shift n).lift_norm p x

lemma last (n : ℕ) (x : ℝ × X) : (t.graph p q n x).2 = x := by
  rw [graph,lift_eq]

lemma commute (n : ℕ) (x : ℝ × X) :
    t.graph p q (n+1) (t.reduced p q n x) = T n (t.graph p q n x) := by
  apply ((t.first p q).shift (n+1)).lift_of_safe p
  intro m
  have H := ((t.first p q).shift n).lift_safe p x (1+m)
  rw [← it_later, show later (later T n) 1 = later T (n+1) by
    funext k; simp [later,Nat.add_assoc]] at H
  exact H

lemma follow (n : ℕ) (x : ℝ × X) :
    t.graph p q n (it (t.reduced p q) n x) = it T n (t.graph p q 0 x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [it,LinearMap.comp_apply,t.commute p q,ih]
    rfl

lemma second : OneStep (t.reduced p q) b (d+h) (2*h) where
  coeff i w := by
    have H := t.quart i (t.graph p q i w)
    rw [t.last p q] at H
    exact H
  rest i w := by
    have H := t.rest i (t.graph p q i w)
    rw [t.last p q] at H
    have hf := norm_fst_le (t.graph p q i w)
    rw [Real.norm_eq_abs,t.isometry p q,Prod.norm_def,Real.norm_eq_abs] at hf
    have H' := hf.trans (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (abs_nonneg _)))
    exact H.trans (by linarith only [mul_le_mul_of_nonneg_left H' p.hn])

lemma pure (i : ℕ) : |(t.graph p q i (e X)).1| ≤ θ := by
  let g := t.graph p q
  have hb := q.pos
  have ha := p.pos
  have hθ := p.width
  have hh := p.hn
  have bnd (n : ℕ) : |(g n (e X)).1| ≤ 1 := by
    have H := norm_fst_le (g n (e X))
    rw [Real.norm_eq_abs,show ‖g n (e X)‖ = ‖e X‖ from t.isometry p q _ _,e,
      Prod.norm_def,norm_one,norm_zero,max_eq_left zero_le_one] at H
    exact H
  have step (n : ℕ) : a * |(g n (e X)).1| ≤ b * |(g (n+1) (e X)).1| + 2*h := by
    let v := g n (e X)
    have hv : v.2 = (1,0) := t.last p q _ _
    have H := t.quad n v
    have F := t.quart n v
    have R := t.rest n v
    rw [hv] at H F R
    simp only [norm_zero,mul_zero,abs_nonpos_iff,sub_eq_zero,mul_one,abs_one,add_zero] at H F R
    have rem : ‖t.reduced p q n (e X) - b • e X‖ ≤ 2*h := by
      change ‖(T n v).2 - b • ((1,0) : ℝ × X)‖ ≤ _
      rw [Prod.norm_def,Prod.fst_sub,F,Prod.smul_fst,smul_eq_mul,mul_one,sub_self,norm_zero,
        Prod.snd_sub,Prod.smul_snd,smul_zero,sub_zero,max_le_iff]
      refine ⟨by positivity, R.trans ?_⟩
      have h1 : |v.1| ≤ 1 := bnd n
      nlinarith
    have liftRem := (t.isometry p q (n+1) _).le.trans rem
    rw [map_sub,map_smul,t.commute p q] at liftRem
    have H' := (norm_fst_le _).trans liftRem
    rw [Real.norm_eq_abs,Prod.fst_sub,Prod.smul_fst,smul_eq_mul] at H'
    change |(T n v).1 - b * (g (n+1) (e X)).1| ≤ _ at H'
    rw [H] at H'
    have Y := abs_sub_abs_le_abs_sub (a * v.1) (b * (g (n+1) (e X)).1)
    rw [abs_mul,abs_mul,abs_of_pos ha,abs_of_pos hb] at Y
    change a * |v.1| ≤ _
    linarith only [Y,H']
  have H (k n : ℕ) : |(g n (e X)).1| ≤ θ + (1/2:ℝ)^k := by
    induction k generalizing n with
    | zero => rw [pow_zero]; linarith [bnd n]
    | succ k ih =>
      rw [pow_succ]
      apply le_of_mul_le_mul_left _ ha
      have hba : b ≤ a/2 := by linarith [p.fast]
      linarith only [step n,mul_le_mul_of_nonneg_left (ih (n+1)) hb.le,
        mul_le_mul_of_nonneg_right hba (show 0 ≤ θ + (1/2:ℝ)^k by positivity),p.tiny]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_add θ
  rw [add_zero] at ht
  exact ge_of_tendsto ht (Eventually.of_forall fun k => H k i)

def A₂ := (t.first p q).factor p

def A₄ := (t.second p q).factor q ∘ₗ LinearMap.snd ℝ ℝ (ℝ × X)

def fourth (n : ℕ) := t.graph p q n (mode (t.reduced p q) n)

lemma fourth_close (n : ℕ) :
    ‖t.fourth p q n - ((0,1,0) : ℝ × ℝ × X)‖ ≤ 2*θ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (t.graph p q n (e X)) _).trans ?_
  rw [fourth,← map_sub,t.isometry p q,two_mul]
  refine add_le_add ((t.second p q).multiplier q n).2.2 ?_
  rw [Prod.norm_def,Prod.snd_sub,t.last p q,Prod.fst_sub,sub_zero,
    show e X = ((1,0) : ℝ × X) from rfl, sub_self,norm_zero,Real.norm_eq_abs,max_le_iff]
  exact ⟨t.pure p q n,p.width.le⟩

theorem expansion (v : ℝ × ℝ × X) (n : ℕ) :
    ‖it T n v - (t.A₂ p q v * ∏ i ∈ Finset.range n, mult T i) • mode T n -
      (t.A₄ p q v * ∏ i ∈ Finset.range n, mult (t.reduced p q) i) • t.fourth p q n‖ ≤
      (2*h+(d+h))^n * ‖v.2.2‖ := by
  have H : t.graph p q 0 v.2 = v - t.A₂ p q v • e (ℝ × X) := by
    have H₁ : (v - t.A₂ p q v • e (ℝ × X)).2 = v.2 := by simp [e]
    rw [← H₁]
    have he : later T 0 = T := by funext i; simp [later]
    exact ((t.first p q).shift 0).lift_of_safe p (by rw [he]; exact (t.first p q).safe p v)
  have H₂ := t.follow p q n v.2
  rw [H,map_sub,map_smul] at H₂
  rw [(t.first p q).product p,mul_smul,(t.first p q).column p,← H₂,fourth,
    ← map_smul,← map_sub,t.isometry p q]
  exact (t.second p q).expansion q v.2 n
end TwoStep
end ConformalPhi4.Abstract
