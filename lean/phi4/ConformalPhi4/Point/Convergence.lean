import ConformalPhi4.Limit.Convergence

/-! 两级弱极限若有紧支 Laplace 收敛，则紧支测试的任意混合矩均收敛。
此引理对一般滤子成立，两个极限可以分别使用。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Abstract (lap)
set_option maxHeartbeats 900000
variable {ι : Type*} {l : Filter ι} {v : ι → Law} {ν : Law} {Z : Test → ℝ} {n : ℕ}

private def sqMoment (f : Fin n → Test) (u : Test) (φ : Field R3) :=
  (∏ i, φ (f i)) ^ 2 * Real.exp (φ u)

private lemma sqMoment_nn (f : Fin n → Test) (u : Test) (φ : Field R3) :
    0 ≤ sqMoment f u φ := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

private lemma sq_bound (h : LaplaceLimit v l Z) (f : Fin n → Test)
    (hf : ∀ i, HasCompactSupport (f i)) (u : Test) (hu : HasCompactSupport u) :
    (∀ i, Integrable (sqMoment f u) (v i)) ∧
    ∃ B : ℝ, ∀ᶠ i in l, (∫ φ, sqMoment f u φ ∂v i) ≤ B := by
  induction n generalizing u with
  | zero =>
    have e : sqMoment f u = fun φ : Field R3 => Real.exp (φ u) := by
      funext φ; simp [sqMoment]
    rw [e]
    exact ⟨fun i => h.1 i _ hu,_,h.eventually hu⟩
  | succ n ih =>
    let g := fun i : Fin n => f i.succ
    let a := u + (2:ℝ) • f 0
    let b := u + (-2:ℝ) • f 0
    obtain ⟨ha,A,hA⟩ := ih g (fun i => hf i.succ) a (line_cs hu (hf 0) 2)
    obtain ⟨hb,B,hB⟩ := ih g (fun i => hf i.succ) b (line_cs hu (hf 0) (-2))
    have he (t : ℝ) : t^2 ≤ Real.exp (2*t) + Real.exp (-2*t) := by
      have hx : |t| ≤ Real.exp |t| :=
        (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
      have hy := pow_le_pow_left₀ (abs_nonneg _) hx 2
      rw [sq_abs,sq (Real.exp |t|),← Real.exp_add] at hy
      refine hy.trans ?_
      rcases abs_cases t with ⟨h',_⟩|⟨h',_⟩ <;> rw [h']
      · rw [← two_mul]; exact le_add_of_nonneg_right (Real.exp_pos _).le
      rw [← two_mul,mul_neg,← neg_mul]; exact le_add_of_nonneg_left (Real.exp_pos _).le
    have hle (φ) : sqMoment f u φ ≤ sqMoment g a φ + sqMoment g b φ := by
      simp only [sqMoment,a,b,g,Fin.prod_univ_succ,mul_pow,map_add,map_smul,smul_eq_mul,
        Real.exp_add]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (he _) (sq_nonneg _))
        (Real.exp_pos _).le).trans_eq ?_
      ring
    have hc : Continuous (sqMoment f u) :=
      ((continuous_finsetProd _ fun i _ => FieldBorel.cont_ev (f i)).pow 2).mul
        (FieldBorel.cont_ev u).rexp
    have hi (i) : Integrable (sqMoment f u) (v i) :=
      ((ha i).add (hb i)).mono' hc.aestronglyMeasurable (ae_of_all _ fun φ =>
        (Real.norm_of_nonneg (sqMoment_nn _ _ _)).le.trans (hle φ))
    refine ⟨hi,A+B,?_⟩
    filter_upwards [hA,hB] with i h₁ h₂
    refine (integral_mono (hi i) ((ha i).add (hb i)) hle).trans ?_
    rw [integral_add' (ha i) (hb i)]
    exact add_le_add h₁ h₂

variable [l.NeBot] [∀ i, IsProbabilityMeasure (v i)] [IsProbabilityMeasure ν]

private lemma weak_signed {F : Field R3 → ℝ} (hc : Continuous F)
    (hw : WeakLim v l ν) (hi : ∀ i, Integrable (fun φ => (F φ)^2) (v i))
    {B : ℝ} (hb : ∀ᶠ i in l, (∫ φ, (F φ)^2 ∂v i) ≤ B) :
    Integrable F ν ∧ Tendsto (fun i => ∫ φ, F φ ∂v i) l (𝓝 (∫ φ, F φ ∂ν)) := by
  have aux (G : Field R3 → ℝ) (hg : Continuous G) (hp : ∀ φ, 0 ≤ G φ)
      (hle : ∀ φ, G φ ≤ |F φ|) :
      (∀ i, Integrable G (v i)) ∧ Integrable G ν ∧
      Tendsto (fun i => ∫ φ, G φ ∂v i) l (𝓝 (∫ φ, G φ ∂ν)) := by
    have h₂ (φ) : G φ ^ 2 ≤ F φ ^ 2 :=
      (pow_le_pow_left₀ (hp φ) (hle φ) 2).trans_eq (sq_abs _)
    have hgi (i) : Integrable G (v i) :=
      ((integrable_const 1).add (hi i)).mono' hg.aestronglyMeasurable
        (ae_of_all _ fun φ => by
          rw [Real.norm_of_nonneg (hp φ)]
          change G φ ≤ 1 + F φ ^ 2
          nlinarith [h₂ φ,sq_nonneg (G φ - 1)])
    have hg₂ (i) : Integrable (fun φ => G φ ^ 2) (v i) :=
      (hi i).mono' (hg.pow 2).aestronglyMeasurable (ae_of_all _ fun φ =>
        (Real.norm_of_nonneg (sq_nonneg _)).le.trans (h₂ φ))
    exact ⟨hgi,weak_moment hw hg hp hgi hg₂ (B := B)
      (hb.mono fun i h => (integral_mono (hg₂ i) (hi i) h₂).trans h)⟩
  let A := fun φ => max (F φ) 0
  let C := fun φ => max (-F φ) 0
  obtain ⟨ha,ha',hta⟩ := aux A (hc.max continuous_const) (fun _ => le_max_right ..)
    (fun _ => max_le (le_abs_self _) (abs_nonneg _))
  obtain ⟨hb',hc',htb⟩ := aux C (hc.neg.max continuous_const) (fun _ => le_max_right ..)
    (fun _ => max_le (neg_le_abs _) (abs_nonneg _))
  have he : F = A - C := by
    ext x; simp only [Pi.sub_apply,A,C]; exact (max_zero_sub_max_neg_zero_eq_self _).symm
  rw [he,integral_sub' ha' hc']
  exact ⟨ha'.sub hc',(hta.sub htb).congr fun i => (integral_sub' (ha i) (hb' i)).symm⟩

theorem LaplaceLimit.products (h : LaplaceLimit v l Z) (hw : WeakLim v l ν)
    (f : Fin n → Test) (hf : ∀ i, HasCompactSupport (f i)) :
    Integrable (fun φ => ∏ i, φ (f i)) ν ∧
    Tendsto (fun j => ∫ φ, ∏ i, φ (f i) ∂v j) l (𝓝 (∫ φ, ∏ i, φ (f i) ∂ν)) := by
  obtain ⟨hi,B,hB⟩ := sq_bound h f hf 0 HasCompactSupport.zero
  have he : sqMoment f 0 = fun φ : Field R3 => (∏ i, φ (f i)) ^ 2 := by
    funext φ; simp [sqMoment]
  rw [he] at hi hB
  exact weak_signed (continuous_finsetProd _ fun i _ => FieldBorel.cont_ev (f i)) hw hi hB

theorem MomentLimit.diagonal_products {z : ℕ → ℕ → Law} (h : MomentLimit z ν)
    (f : Fin n → Test) (hf : ∀ i, HasCompactSupport (f i)) :
    Tendsto (fun j => ∫ φ, ∏ i, φ (f i) ∂z j j) atTop (𝓝 (∫ φ, ∏ i, φ (f i) ∂ν)) := by
  have := h.probAt
  have ht : Tendsto (fun j : ℕ => (j,j)) atTop atTop := by
    refine tendsto_atTop.2 fun p => ?_
    filter_upwards [eventually_ge_atTop p.1,eventually_ge_atTop p.2] with i hi hj using ⟨hi,hj⟩
  exact (h.limit.products h.weak f hf).2.comp ht

end
end ConformalPhi4.Limit
