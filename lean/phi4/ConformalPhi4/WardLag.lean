import ConformalPhi4.Abstract.Columns

/-! The weight-one estimate uses one previous layer. A redundant coordinate
in the last summand stores this layer, multiplied by a small fixed number.
It never enters the next physical output. -/
noncomputable section
namespace ConformalPhi4.Abstract
open Dichotomy
set_option maxHeartbeats 1100000
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {a b d h t : ℝ}

structure Lagged (T : ℕ → Module.End ℝ (ℝ × X)) (S : ℕ → Module.End ℝ (ℝ × Y)) (t : ℝ) where
  pos : 0 < t
  drop : (ℝ × Y) →ₗ[ℝ] (ℝ × X)
  start : (ℝ × X) →ₗ[ℝ] (ℝ × Y)
  initial : ∀ v, drop (start v) = v
  lead : drop (e Y) = e X
  cost : ∀ v, ‖drop v‖ ≤ ‖v‖
  step : ∀ i v, drop (S i v) = T i (drop v)
  bound : ∀ i v, t * ‖drop v‖ ≤ ‖S i v‖

variable {T : ℕ → Module.End ℝ (ℝ × X)} {S : ℕ → Module.End ℝ (ℝ × Y)}
  (p : Lagged T S t)

lemma Lagged.read (v : ℝ × X) (n : ℕ) :
    p.drop (it S n (p.start v)) = it T n v := by
  induction n with
  | zero => exact p.initial v
  | succ n ih => rw [it,it,LinearMap.comp_apply,LinearMap.comp_apply,p.step,ih]

theorem Lagged.control (v : ℝ × X) (n : ℕ) :
    ‖it T n v‖ ≤ ‖it S n (p.start v)‖ ∧
    t * ‖it T n v‖ ≤ ‖it S (n+1) (p.start v)‖ := by
  rw [← p.read]
  exact ⟨p.cost _,p.bound n _⟩

theorem lagOdd (T : ℕ → Module.End ℝ (ℝ × X)) {t : ℝ} (ht : 0 < t) :
    ∃ S : ℕ → Module.End ℝ (ℝ × X × (ℝ × X)), ∃ _p : Lagged T S t,
    ∀ {a d h : ℝ}, 0 < a → t ≤ d → t ≤ h → OddColumns T a d h → OddColumns S a d h := by
  let Y := X × (ℝ × X)
  let D : (ℝ × Y) →ₗ[ℝ] (ℝ × X) := (LinearMap.fst ℝ ℝ Y).prod
    ((LinearMap.fst ℝ X (ℝ × X)).comp (LinearMap.snd ℝ ℝ Y))
  let I : (ℝ × X) →ₗ[ℝ] (ℝ × Y) := (LinearMap.fst ℝ ℝ X).prod
    ((LinearMap.snd ℝ ℝ X).prod (0 : (ℝ × X) →ₗ[ℝ] (ℝ × X)))
  let R (i : ℕ) := (T i).comp D
  let S (i : ℕ) := ((LinearMap.fst ℝ ℝ X).comp (R i)).prod
    (((LinearMap.snd ℝ ℝ X).comp (R i)).prod (t • D))
  refine ⟨S,⟨ht,D,I,fun _ => rfl,rfl,fun v => ?_,fun _ _ => rfl,fun i v => ?_⟩,?_⟩
  · exact max_le (norm_fst_le v) ((norm_fst_le v.2).trans (norm_snd_le v))
  · rw [← Real.norm_of_nonneg ht.le,← norm_smul]
    exact (norm_snd_le (S i v).2).trans (norm_snd_le _)
  intro a d h ha hd hh H
  constructor
  · intro i
    refine ⟨(H.wick i).1,max_le (H.wick i).2 ?_⟩
    change ‖t • (e X)‖ ≤ h
    simpa [norm_smul,Real.norm_of_nonneg ht.le,e,Prod.norm_def] using And.intro hh (ht.le.trans hh)
  · intro i z
    have hn := norm_fst_le z
    have h₀ := ht.le.trans hd
    have h₁ := H.projected i z.1
    refine ⟨h₁.1.trans (mul_le_mul_of_nonneg_left hn (by positivity)),
      max_le (h₁.2.trans (mul_le_mul_of_nonneg_left hn h₀)) ?_⟩
    change ‖t • ((0:ℝ),z.1)‖ ≤ d * ‖z‖
    rw [norm_smul,Real.norm_of_nonneg ht.le,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    exact mul_le_mul hd hn (norm_nonneg _) h₀

theorem lagEven (T : ℕ → Module.End ℝ (ℝ × ℝ × X)) {t : ℝ} (ht : 0 < t) :
    ∃ S : ℕ → Module.End ℝ (ℝ × ℝ × X × (ℝ × ℝ × X)), ∃ p : Lagged T S t,
    p.drop (0,1,0) = (0,1,0) ∧
    ∀ {a b d h : ℝ}, 0 < a → 0 < b → t ≤ d → t ≤ h → EvenColumns T a b d h →
      EvenColumns S a b d h := by
  let V := ℝ × ℝ × X
  let Y := X × V
  let R : (ℝ × ℝ × Y) →ₗ[ℝ] (ℝ × Y) := LinearMap.snd ℝ ℝ _
  let D : (ℝ × ℝ × Y) →ₗ[ℝ] V := (LinearMap.fst ℝ ℝ _).prod
    (((LinearMap.fst ℝ ℝ Y).comp R).prod
      ((LinearMap.fst ℝ X V).comp ((LinearMap.snd ℝ ℝ Y).comp R)))
  let r : V →ₗ[ℝ] (ℝ × X) := LinearMap.snd ℝ ℝ _
  let I : V →ₗ[ℝ] (ℝ × ℝ × Y) := (LinearMap.fst ℝ ℝ _).prod
    (((LinearMap.fst ℝ ℝ X).comp r).prod
      (((LinearMap.snd ℝ ℝ X).comp r).prod (0 : V →ₗ[ℝ] V)))
  let U (i : ℕ) := (T i).comp D
  let S (i : ℕ) := ((LinearMap.fst ℝ ℝ _).comp (U i)).prod
    (((LinearMap.fst ℝ ℝ X).comp (r.comp (U i))).prod
      (((LinearMap.snd ℝ ℝ X).comp (r.comp (U i))).prod (t • D)))
  refine ⟨S,⟨ht,D,I,fun _ => rfl,rfl,fun v => ?_,fun _ _ => rfl,fun i v => ?_⟩,rfl,?_⟩
  · exact max_le (norm_fst_le v) ((max_le (norm_fst_le v.2)
      ((norm_fst_le v.2.2).trans (norm_snd_le v.2))).trans (norm_snd_le v))
  · rw [← Real.norm_of_nonneg ht.le,← norm_smul]
    exact (norm_snd_le (S i v).2.2).trans ((norm_snd_le (S i v).2).trans (norm_snd_le _))
  intro a b d h ha hb hd hh H
  constructor
  · intro i
    refine ⟨(H.wick₂ i).1,(H.wick₂ i).2.1,max_le (H.wick₂ i).2.2 ?_⟩
    change ‖t • ((1:ℝ),(0:ℝ),(0:X))‖ ≤ h
    simpa [norm_smul,Real.norm_of_nonneg ht.le,Prod.norm_def] using And.intro hh (ht.le.trans hh)
  · intro i
    refine ⟨(H.wick₄ i).1,(H.wick₄ i).2.1,max_le (H.wick₄ i).2.2 ?_⟩
    change ‖t • ((0:ℝ),(1:ℝ),(0:X))‖ ≤ h
    simpa [norm_smul,Real.norm_of_nonneg ht.le,Prod.norm_def] using And.intro hh (ht.le.trans hh)
  · intro i z
    have hn := norm_fst_le z
    have h₀ := ht.le.trans hd
    have h₁ := H.projected i z.1
    refine ⟨h₁.1.trans (mul_le_mul_of_nonneg_left hn (by positivity)),
      h₁.2.1.trans (mul_le_mul_of_nonneg_left hn (by positivity)),
      max_le (h₁.2.2.trans (mul_le_mul_of_nonneg_left hn h₀)) ?_⟩
    change ‖t • ((0:ℝ),(0:ℝ),z.1)‖ ≤ d * ‖z‖
    rw [norm_smul,Real.norm_of_nonneg ht.le,Prod.norm_def,Prod.norm_def,norm_zero,
      max_eq_right (norm_nonneg _),max_eq_right (norm_nonneg _)]
    exact mul_le_mul hd hn (norm_nonneg _) h₀

end ConformalPhi4.Abstract
