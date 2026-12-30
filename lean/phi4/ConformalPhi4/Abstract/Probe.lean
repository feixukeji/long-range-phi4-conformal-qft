import ConformalPhi4.Abstract.Even
open MeasureTheory Filter Topology
open scoped SchwartzMap RealInnerProductSpace
noncomputable section
namespace ConformalPhi4.Abstract
set_option maxHeartbeats 800000

open Dichotomy OneStep
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {a b d h θ K c q B : ℝ}

namespace OneStep
variable {T : ℕ → Module.End ℝ (ℝ × X)}
  (t : OneStep T a d h) (p : Gap a d h θ)
  (F : ℕ → (ℝ × X) →ₗ[ℝ] ℝ)
  (hK : 0 ≤ K) (hc : 0 < c)
  (boundF : ∀ i v, |F i v| ≤ K * ‖v‖)
  (test : ∀ i, c + K*θ ≤ |F i (e X)|)
include t p hK hc boundF test

omit hc in
theorem detect (v : ℝ × X) (i : ℕ) :
    c * |t.factor p v| * (it T i (e X)).1 ≤
      |F i (it T i v)| + K * ((h+d)^i * ‖v.2‖) := by
  have hm : c ≤ |F i (mode T i)| := by
    have H := (boundF i (mode T i - e X)).trans
      (mul_le_mul_of_nonneg_left (t.multiplier p i).2.2 hK)
    rw [map_sub,abs_sub_comm] at H
    linarith [test i,abs_sub_abs_le_abs_sub (F i (e X)) (F i (mode T i))]
  have hi := t.den p i
  have Hb := (boundF i _).trans (mul_le_mul_of_nonneg_left (t.decompose p v i) hK)
  rw [map_sub,map_smul,smul_eq_mul,abs_sub_comm] at Hb
  have H := abs_sub_abs_le_abs_sub (t.factor p v * F i (it T i (e X))) (F i (it T i v))
  have id : |t.factor p v * F i (it T i (e X))| =
      |t.factor p v| * (it T i (e X)).1 * |F i (mode T i)| := by
    conv_lhs => rw [abs_mul,← t.column p i,map_smul,smul_eq_mul,abs_mul,abs_of_pos hi,
      ← mul_assoc]
  linarith only [H,Hb,id,mul_le_mul_of_nonneg_left hm
    (show 0 ≤ |t.factor p v| * (it T i (e X)).1 by positivity)]

theorem eliminate (v : ℝ × X) (hq : 0 ≤ q) (hgap : q < a/2)
    (hF : ∀ i, |F i (it T i v)| ≤ B * q^i) : t.factor p v = 0 := by
  have ha := p.pos
  have hh : h+d < a/2 := by nlinarith [p.fast,p.tiny,p.small]
  have t₁ := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hq (half_pos ha).le) ((div_lt_one (half_pos ha)).mpr hgap)).const_mul B
  have t₂ := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (add_nonneg p.hn p.dn) (half_pos ha).le)
    ((div_lt_one (half_pos ha)).mpr hh)).const_mul (K*‖v.2‖)
  have H : c * |t.factor p v| ≤ 0 := by
    have ht := t₁.add t₂
    simp only [mul_zero,add_zero] at ht
    refine ge_of_tendsto ht (Eventually.of_forall fun i => ?_)
    have Hd := t.detect p F hK boundF test v i
    have Hl := mul_le_mul_of_nonneg_left (t.dominant p i).1 (mul_nonneg hc.le (abs_nonneg (t.factor p v)))
    rw [div_pow q,div_pow (h+d),← mul_div_assoc,← mul_div_assoc,← add_div,le_div_iff₀ (by positivity)]
    linarith only [Hd,Hl,hF i]
  exact abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right H hc)

theorem controlled (v : ℝ × X) (hq : h+d ≤ q)
    (hF : ∀ i, |F i (it T i v)| ≤ B * q^i) (i : ℕ) :
    ‖it T i v‖ ≤ ((B + K*‖v.2‖)/c + ‖v.2‖) * q^i := by
  have Hi := t.detect p F hK boundF test v i
  have h1 := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (add_nonneg p.hn p.dn) hq i) (norm_nonneg v.2)
  have eq : ‖it T i (e X)‖ = (it T i (e X)).1 := by
    rw [Prod.norm_def,Real.norm_eq_abs,abs_of_pos (t.den p i),max_eq_left]
    exact (t.dominant p i).2.trans (mul_le_of_le_one_left (t.den p i).le p.small)
  have H := (t.decompose p v i).trans h1
  have tri := norm_sub_le_norm_sub_add_norm_sub (it T i v) (t.factor p v • it T i (e X)) 0
  rw [sub_zero,sub_zero,norm_smul,Real.norm_eq_abs,eq] at tri
  have H₂ : |t.factor p v| * (it T i (e X)).1 ≤ (B + K*‖v.2‖)/c * q^i := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    linarith only [Hi,hF i,mul_le_mul_of_nonneg_left h1 hK]
  linarith only [tri,H₂,H]
end OneStep

namespace TwoStep
variable {T : ℕ → Module.End ℝ (ℝ × ℝ × X)}
  (t : TwoStep T a b d h) (p : Gap a (2*b) h θ) (w : Gap b (d+h) (2*h) θ)
include t p w

/-- The integrated test at one infrared step controls the entire point trajectory.
q=(1-ε)/L³, starting immediately after the first centering step. -/
theorem point (v : ℝ × ℝ × X) (F : ℕ → (ℝ × ℝ × X) →ₗ[ℝ] ℝ)
    (hK : 0 ≤ K) (hc : 0 < c) (boundF : ∀ i x, |F i x| ≤ K * ‖x‖)
    (test₂ : ∀ i, c + K*θ ≤ |F i (e (ℝ × X))|)
    (test₄ : ∀ i, c + 2*K*θ ≤ |F i (0,1,0)|)
    (hq : 2*h+(d+h) ≤ q) (hgap : q < a/2)
    (hF : ∀ i, |F i (it T i v)| ≤ B * q^i) :
    t.A₂ p w v = 0 ∧ ∀ i,
      ‖it T i v‖ ≤ ((B + K*‖v.2.2‖)/c + ‖v.2.2‖) * q^i := by
  have hq' := (add_nonneg w.hn w.dn).trans hq
  have h2 := (t.first p w).eliminate p F hK hc boundF test₂ v hq' hgap hF
  refine ⟨h2,?_⟩
  let G := fun i => F i ∘ₗ t.graph p w i
  have hG (i : ℕ) (x : ℝ × X) : |G i x| ≤ K*‖x‖ :=
    (boundF i _).trans_eq (congrArg (K * ·) (t.isometry p w i x))
  have gt (i : ℕ) : c+K*θ ≤ |G i (e X)| := by
    have hn : ‖t.graph p w i (e X) - ((0,1,0) : ℝ × ℝ × X)‖ ≤ θ := by
      rw [Prod.norm_def,Prod.snd_sub,t.last p w,Prod.fst_sub,sub_zero,
        show e X = ((1,0) : ℝ × X) from rfl,sub_self,norm_zero,Real.norm_eq_abs,max_le_iff]
      exact ⟨t.pure p w i,p.width.le⟩
    have H := (boundF i _).trans (mul_le_mul_of_nonneg_left hn hK)
    rw [map_sub,abs_sub_comm] at H
    change c+K*θ ≤ |F i (t.graph p w i (e X))|
    linarith [test₄ i,abs_sub_abs_le_abs_sub (F i (0,1,0)) (F i (t.graph p w i (e X)))]
  have he : later T 0 = T := by funext k; simp [later]
  have H : t.graph p w 0 v.2 = v := by
    exact ((t.first p w).shift 0).lift_of_safe p (by
      rw [he]; simpa [h2] using (t.first p w).safe p v)
  have eq (i : ℕ) : t.graph p w i (it (t.reduced p w) i v.2) = it T i v := by
    rw [t.follow p w,H]
  have hF' (i : ℕ) : |G i (it (t.reduced p w) i v.2)| ≤ B*q^i := by
    simp only [G,LinearMap.comp_apply,eq]; exact hF i
  intro i
  rw [← eq i,t.isometry p w]
  exact (t.second p w).controlled w G hK hc hG gt v.2 hq hF' i
end TwoStep
end ConformalPhi4.Abstract
