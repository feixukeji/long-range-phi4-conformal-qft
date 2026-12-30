import ConformalPhi4.Abstract.Scalar
open MeasureTheory Filter Topology
open scoped SchwartzMap RealInnerProductSpace
noncomputable section
namespace ConformalPhi4.Abstract
set_option maxHeartbeats 800000

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {K C B ε t s r F U : ℝ} {l l' : Layer X}

lemma Layer.mix_add (u : Layer X) (ε : ℝ) (v w : X) :
    u.mix ε (v+w) ≤ u.mix ε v + u.mix ε w := by
  unfold mix
  refine max_le ((map_add_le_add u.star v w).trans
    (add_le_add (le_max_left _ _) (le_max_left _ _))) ?_
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg _)).trans ?_
  rw [mul_add]
  exact add_le_add (le_max_right _ _) (le_max_right _ _)

lemma Layer.mix_smul (u : Layer X) (ε a : ℝ) (v : X) :
    u.mix ε (a • v) = |a| * u.mix ε v := by
  unfold mix
  rw [map_smul_eq_mul,norm_smul,Real.norm_eq_abs,mul_left_comm, mul_max_of_nonneg _ _ (abs_nonneg _)]

namespace Transport
variable (T : Transport l l' K C B ε t)

lemma size (x : X) : ‖T.change x‖ ≤ B*t*‖x‖ :=
  (T.src _ _ (Or.inl ⟨rfl,rfl⟩) x).1

lemma diagonal (he : ∀ v, ‖l'.even v‖ ≤ ‖v‖) (x : X) :
    ‖l'.even (T.change (l.even x))‖ ≤ B*t^2*‖x‖ := by
  have h := (T.src _ _ (Or.inl ⟨rfl,rfl⟩) x).2
  have H := (he _).trans h
  simp only [map_add,map_sub,l'.proj,sub_self,add_zero] at H
  exact H

lemma even_change (he : ∀ v, ‖l'.even v‖ ≤ ‖v‖) (h₀ : ∀ v, ‖l.even v‖ ≤ ‖v‖)
    (hB : 0 ≤ B) (ht : 0 ≤ t) (c : ℝ) (w : X) :
    ‖l'.even (T.change (c • l.unit + w))‖ ≤
      B*t^2*(|c| * ‖l.unit‖ + ‖w‖) + B*t*(2*‖w‖) := by
  let x := c • l.unit + w
  have eq : c • l.unit + w = l.even x + (w-l.even w) := by
    simp only [x,map_add,map_smul,l.unit_even]
    abel
  rw [eq,map_add,map_add]
  have hx : ‖x‖ ≤ |c| * ‖l.unit‖ + ‖w‖ := by
    simpa [norm_smul] using norm_add_le (c • l.unit) w
  refine (norm_add_le _ _).trans (add_le_add
    ((T.diagonal he x).trans (mul_le_mul_of_nonneg_left hx (by positivity)))
    ((he _).trans ((T.size _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))))
  exact (norm_sub_le _ _).trans (by linarith [h₀ w])

lemma mixed_change (c : ℝ) (w : X) :
    l'.mix ε (T.change (c • l.unit + w)) ≤ B*t*(ε*|c| + l.mix ε w) := by
  rw [map_add,map_smul]
  have H := (T.src _ _ (Or.inr ⟨rfl,rfl⟩) w).1
  refine (l'.mix_add _ _ _).trans ?_
  rw [Layer.mix_smul]
  linarith only [H,mul_le_mul_of_nonneg_left T.centered (abs_nonneg c)]
end Transport

/-- Source recurrence on the tail on which marks are small. The finitely
many nonprojectable initial steps can be absorbed in the starting budget.
F is the source mass at the first step of this tail. -/
structure Projection (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (K C B ε F s r U : ℝ) where
  layer : ℕ → Layer X
  even : ∀ i w, ‖(layer i).even w‖ ≤ ‖w‖
  unit : ∀ i, ‖(layer i).unit‖ ≤ U
  step : ∀ i : ℕ, Transport (layer i) (layer (i+1)) K C B ε (F*s^i)
  part : ∀ i, ConstantPart (step i) r (r*s)
  w : ℕ → X
  c : ℕ → ℝ
  scalar : ∀ i, c (i+1) = c i + (part i).scalar (w i)
  advance : ∀ i, w (i+1) = (part i).rest (w i) + (step i).change (c i • (layer i).unit + w i)

namespace Projection
variable (u : Projection X K C B ε F s r U) {M : ℝ}

structure Costs (M C B F U s : ℝ) : Prop where
  nn : 0 ≤ B
  fn : 0 ≤ F
  un : 1 ≤ U
  cn : 0 ≤ C
  bound : C ≤ M
  large : B*F*U ≤ M
  same : B*F^2*U ≤ M
  cross : B*F^2 + 2*B*F ≤ M
  sn : 0 ≤ s
  sl : s ≤ 1

variable (p : Costs M C B F U s)
include p
lemma source : Source M s r u.c (fun i => ‖u.w i‖)
    (fun i => ‖(u.layer i).even (u.w i)‖) := by
  have hB := p.nn
  have hF := p.fn
  have hs := p.sn
  have hC := p.cn
  have hM := hC.trans p.bound
  have hb : B*F ≤ M := (le_mul_of_one_le_right (by positivity) p.un).trans p.large
  have hscalar (i : ℕ) :
      |u.c (i+1)-u.c i| ≤ C * ‖(u.layer i).even (u.w i)‖ := by
    rw [u.scalar,add_sub_cancel_left,← (u.part i).scalar_even]
    exact ((u.part i).bound _).2.1
  constructor
  · constructor
    · exact fun _ => norm_nonneg _
    · intro i
      rw [one_mul]
      exact (hscalar i).trans (mul_le_mul p.bound
        ((u.even i _).trans (le_add_of_nonneg_right (by positivity)))
        (norm_nonneg _) hM)
    · intro i
      rw [u.advance]
      refine (norm_add_le _ _).trans (add_le_add ((u.part i).bound _).2.2.1
        (((u.step i).size _).trans ?_))
      have h₁ := norm_add_le (u.c i • (u.layer i).unit) (u.w i)
      rw [norm_smul,Real.norm_eq_abs] at h₁
      refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
      have h₂ := (mul_le_mul_of_nonneg_left (u.unit i) (show 0 ≤ B*F by positivity)).trans p.large
      linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ s^i*|u.c i| by positivity),
        mul_le_mul_of_nonneg_right hb (show 0 ≤ s^i*‖u.w i‖ by positivity)]
  · exact fun _ => norm_nonneg _
  · exact fun i => u.even i _
  · intro i
    exact (hscalar i).trans (mul_le_mul p.bound
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
      (norm_nonneg _) hM)
  · intro i
    rw [u.advance,map_add,← (u.part i).rest_parity]
    refine (norm_add_le _ _).trans (add_le_add ((u.part i).even_gain _ ((u.layer i).proj _))
      (((u.step i).even_change (u.even _) (u.even _) hB (by positivity) _ _).trans ?_))
    have h₂ := (mul_le_mul_of_nonneg_left (u.unit i) (show 0 ≤ B*F^2 by positivity)).trans p.same
    have h₃ : B*F^2*s^i + 2*B*F ≤ M := le_trans (add_le_add
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hs p.sl)) le_rfl) p.cross
    linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ (s^i)^2*|u.c i| by positivity),
      mul_le_mul_of_nonneg_right h₃ (show 0 ≤ s^i*‖u.w i‖ by positivity)]

theorem mixed (he : 0 < ε) :
    ScalarStep M s r ε u.c (fun i => (u.layer i).mix ε (u.w i) / ε) := by
  have hB := p.nn
  have hF := p.fn
  have hs := p.sn
  have hM := p.cn.trans p.bound
  have hb : B*F ≤ M := (le_mul_of_one_le_right (by positivity) p.un).trans p.large
  have hn (i : ℕ) : 0 ≤ (u.layer i).mix ε (u.w i) :=
    le_max_of_le_right (by positivity)
  constructor
  · exact fun i => div_nonneg (hn i) he.le
  · intro i
    rw [u.scalar,add_sub_cancel_left]
    refine ((u.part i).bound _).1.trans ((mul_le_mul_of_nonneg_right p.bound (hn i)).trans ?_)
    rw [mul_add]
    exact (le_of_eq (by field_simp : M * (u.layer i).mix ε (u.w i) =
      ε*M*((u.layer i).mix ε (u.w i)/ε))).trans (le_add_of_nonneg_right (by positivity))
  · intro i
    rw [u.advance,div_le_iff₀ he]
    refine ((u.layer (i+1)).mix_add _ _ _).trans ((add_le_add
      ((u.part i).bound _).2.2.2 ((u.step i).mixed_change _ _)).trans ?_)
    have H := mul_le_mul_of_nonneg_right hb
      (show 0 ≤ s^i*(ε*|u.c i| + (u.layer i).mix ε (u.w i)) from
        mul_nonneg (by positivity) (add_nonneg (by positivity) (hn i)))
    rw [add_mul,mul_assoc r,div_mul_cancel₀ _ he.ne',mul_assoc (M*s^i),add_mul,div_mul_cancel₀ _ he.ne']
    linarith only [H]
end Projection
end ConformalPhi4.Abstract
