import ConformalPhi4.UV.Bulk.Reduction

/-! 从指数内部多项式的混合射流与零阶的稳定性推出指数差的完整射流。
求导时只用标量指数界一次。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Bulk
open BMS Tiling Classical Extraction Polymer Coupling
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
set_option Elab.async false

namespace ExpJet
open private BMS.dslot BMS.slot_eq BMS.slot_le BMS.slot_smooth from ConformalPhi4.WardJetProduct
open private BMS.sharp_add_le from ConformalPhi4.BMSActivityAlgebra

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Seminorm ℝ E} {x : E} {f g u v : E → ℂ} {a b d M : ℝ} {n : ℕ}

def Cap (p : Seminorm ℝ E) (x : E) (n : ℕ) (f : E → ℂ) (a : ℝ) :=
  ∀ j ≤ n, jetCoeff p f x j ≤ ENNReal.ofReal a

structure Both (p : Seminorm ℝ E) (x : E) (n : ℕ) (d a : ℝ) (f g : E → ℂ) : Prop where
  left : ContDiff ℝ n f
  right : ContDiff ℝ n g
  fst : Cap p x n f a
  snd : Cap p x n g a
  gap : Cap p x n (f-g) (a*d)

lemma Cap.mul (F : Cap p x n f a) (G : Cap p x n g b) (hf : ContDiff ℝ n f)
    (hg : ContDiff ℝ n g) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Cap p x n (fun y => f y * g y) ((2:ℝ)^n * (a*b)) := by
  intro i hi
  have hf' : ContDiff ℝ i f := hf.of_le (by exact_mod_cast hi)
  have hg' : ContDiff ℝ i g := hg.of_le (by exact_mod_cast hi)
  refine (jetCoeff_mul_le p hf' hg' x).trans ?_
  refine le_trans (b := ∑ j ∈ range (i+1),
      (i.choose j : ℝ≥0∞) * (ENNReal.ofReal a * ENNReal.ofReal b))
    (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (mul_le_mul
      (F j ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hi))
      (G _ ((Nat.sub_le _ _).trans hi)) zero_le zero_le) zero_le) ?_
  rw [← sum_mul,← Nat.cast_sum,Nat.sum_range_choose,← ENNReal.ofReal_mul ha,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by
    push_cast; exact pow_le_pow_right₀ one_le_two hi) (mul_nonneg ha hb))

lemma Cap.add (F : Cap p x n f a) (G : Cap p x n g b) (hf : ContDiff ℝ n f)
    (hg : ContDiff ℝ n g) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Cap p x n (fun y => f y + g y) (a+b) := by
  intro i hi
  unfold jetCoeff
  rw [fun_iteratedFDeriv_add_apply ((hf.of_le (by exact_mod_cast hi)).contDiffAt)
    ((hg.of_le (by exact_mod_cast hi)).contDiffAt),ENNReal.ofReal_add ha hb]
  exact (BMS.sharp_add_le _ _ _).trans (add_le_add (F _ hi) (G _ hi))

lemma Both.mul (F : Both p x n d a f g) (G : Both p x n d b u v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    Both p x n d (2^(n+1)*(a*b)) (fun y => f y*u y) (fun y => g y*v y) := by
  have ht : 2^n*(a*b) ≤ 2^(n+1)*(a*b) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.le_succ _)) (by positivity)
  refine ⟨F.left.mul G.left,F.right.mul G.right,
    fun _ h => (F.fst.mul G.fst F.left G.left ha hb _ h).trans (ENNReal.ofReal_le_ofReal ht),
    fun _ h => (F.snd.mul G.snd F.right G.right ha hb _ h).trans (ENNReal.ofReal_le_ofReal ht),?_⟩
  have h₁ := F.gap.mul G.fst (F.left.sub F.right) G.left (mul_nonneg ha hd) hb
  have h₂ := F.snd.mul G.gap F.right (G.left.sub G.right) ha (mul_nonneg hb hd)
  have h := h₁.add h₂ ((F.left.sub F.right).mul G.left) (F.right.mul (G.left.sub G.right))
    (by positivity) (by positivity)
  rw [show (fun y => f y*u y) - (fun y => g y*v y) =
    (fun y => (f-g) y * u y + g y * (u-v) y) from funext fun y => by simp only [Pi.sub_apply]; ring]
  rw [show (2:ℝ)^n * (a*d*b) + 2^n * (a*(b*d)) = 2^(n+1)*(a*b)*d by ring] at h
  exact h

lemma Both.slot (F : Both p x (n+1) d a f g) {z : E} (hz : p z ≤ 1) :
    Both p x n d a (BMS.dslot f z) (BMS.dslot g z) := by
  refine ⟨BMS.slot_smooth F.left _,BMS.slot_smooth F.right _,
    fun _ hi => (BMS.slot_le F.left hz _ hi).trans (F.fst _ (Nat.succ_le_succ hi)),
    fun _ hi => (BMS.slot_le F.right hz _ hi).trans (F.snd _ (Nat.succ_le_succ hi)),?_⟩
  have he : BMS.dslot f z - BMS.dslot g z = BMS.dslot (f-g) z := by
    funext y
    rw [Pi.sub_apply,BMS.dslot,BMS.dslot,BMS.dslot,fderiv_sub (F.left.differentiable (by simp) y)
      (F.right.differentiable (by simp) y)]
    rfl
  rw [he]
  exact fun _ hi => (BMS.slot_le (F.left.sub F.right) hz _ hi).trans (F.gap _ (Nat.succ_le_succ hi))

lemma Cap.of_slots (hf : ContDiff ℝ (n+1:ℕ) f) (hx : ‖f x‖ ≤ a)
    (hd : ∀ z, p z ≤ 1 → Cap p x n (BMS.dslot f z) a) : Cap p x (n+1) f a := by
  intro j hj
  cases j with
  | zero =>
    exact iSup_le fun v => by rw [iteratedFDeriv_zero_apply]; exact ENNReal.ofReal_le_ofReal hx
  | succ j =>
    have hi := Nat.le_of_succ_le_succ hj
    refine iSup_le fun v => ?_
    let w := fun i => (v i).val
    have he := BMS.slot_eq hf (w (Fin.last j)) x hi (Fin.init w)
    rw [Fin.snoc_init_self] at he
    rw [← he]
    exact (sharp_eval_le _ _ (fun i => (v i.castSucc).property)).trans
      (hd _ (v _).property _ hi)

lemma Cap.value (F : Cap p x n f a) (ha : 0 ≤ a) : ‖f x‖ ≤ a := by
  have he := (sharp_eval_le (p := p) (iteratedFDeriv ℝ 0 f x) (fun _ => 0)
    (fun i => Fin.elim0 i)).trans (F _ (Nat.zero_le n))
  rw [iteratedFDeriv_zero_apply] at he
  exact (ENNReal.ofReal_le_ofReal_iff ha).mp he

def factor : ℕ → ℝ
  | 0 => 1
  | j+1 => 2^(j+1)*factor j

lemma factor_one (n : ℕ) : 1 ≤ factor n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) ih

def price (n : ℕ) (a M : ℝ) := factor n * a^(n+1) * M

lemma exp_bound (F : Both p x n d a f g) (ha : 1 ≤ a) (hd : 0 ≤ d) (hm : 0 ≤ M)
    (hf : ‖Complex.exp (f x)‖ ≤ M) (hg : ‖Complex.exp (g x)‖ ≤ M) :
    Both p x n d (price n a M) (fun y => Complex.exp (f y)) (fun y => Complex.exp (g y)) := by
  have ha' := zero_le_one.trans ha
  induction n using Nat.strong_induction_on with
  | h n ih =>
  have hp : M*a ≤ price n a M := by
    rw [mul_comm,price]
    exact mul_le_mul_of_nonneg_right ((le_self_pow₀ ha (Nat.succ_ne_zero _)).trans
      (le_mul_of_one_le_left (by positivity) (factor_one n))) hm
  have hM := (le_mul_of_one_le_right hm ha).trans hp
  have hv : ‖Complex.exp (f x) - Complex.exp (g x)‖ ≤ price n a M * d := by
    let r := max (f x).re (g x).re
    have hr : Real.exp r ≤ M := by
      rw [Complex.norm_exp] at hf hg
      unfold r; rcases le_total (f x).re (g x).re with hu|hu
      · rwa [max_eq_right hu]
      · rwa [max_eq_left hu]
    exact (cexp_sub_le (le_max_left ..) (le_max_right ..)).trans
      ((mul_le_mul hr (F.gap.value (by positivity)) (norm_nonneg _) hm).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hp hd))
  cases n with
  | zero =>
    have aux {w : E → ℂ} {b : ℝ} (hw : ‖w x‖ ≤ b) : Cap p x 0 w b := by
      intro j hj
      obtain rfl := Nat.eq_zero_of_le_zero hj
      exact iSup_le fun _ => by rw [iteratedFDeriv_zero_apply]; exact ENNReal.ofReal_le_ofReal hw
    exact ⟨F.left.cexp,F.right.cexp,aux (hf.trans hM),aux (hg.trans hM),aux hv⟩
  | succ j =>
    have hF : Both p x j d a f g := ⟨F.left.of_le (by simp),F.right.of_le (by simp),
      fun _ hi => F.fst _ (Nat.le_succ_of_le hi),fun _ hi => F.snd _ (Nat.le_succ_of_le hi),
      fun _ hi => F.gap _ (Nat.le_succ_of_le hi)⟩
    have he : Both p x j d (price j a M) (fun y => Complex.exp (f y)) (fun y => Complex.exp (g y)) :=
      ih j (Nat.lt_succ_self _) hF
    let u := fun y => Complex.exp (f y)
    let v := fun y => Complex.exp (g y)
    have hs (z) (hz : p z ≤ 1) :
        Both p x j d (price (j+1) a M) (BMS.dslot u z) (BMS.dslot v z) := by
      have hp' := zero_le_one.trans (factor_one j)
      have h := he.mul (F.slot hz) (by unfold price; positivity) ha' hd
      have eq {w : E → ℂ} (hw : ContDiff ℝ (j+1:ℕ) w) :
          BMS.dslot (fun y => Complex.exp (w y)) z = fun y => Complex.exp (w y)*BMS.dslot w z y :=
        funext fun y => JetChange.dir_exp hw z y
      unfold u v
      rw [eq F.left,eq F.right,show price (j+1) a M = 2^(j+1)*(price j a M*a) by
        unfold price; rw [factor]; ring]
      exact h
    have h₁ : ContDiff ℝ ((j+1):ℕ) u := F.left.cexp
    have h₂ : ContDiff ℝ ((j+1):ℕ) v := F.right.cexp
    refine ⟨h₁,h₂,Cap.of_slots h₁ (hf.trans hM) (fun z hz => (hs z hz).fst),
      Cap.of_slots h₂ (hg.trans hM) (fun z hz => (hs z hz).snd),
      Cap.of_slots (h₁.sub h₂) hv ?_⟩
    intro z hz
    have eq : BMS.dslot (u-v) z = BMS.dslot u z - BMS.dslot v z := by
      funext y
      rw [Pi.sub_apply,BMS.dslot,BMS.dslot,BMS.dslot,fderiv_sub (h₁.differentiable (by simp) y)
        (h₂.differentiable (by simp) y)]
      rfl
    rw [eq]
    exact (hs z hz).gap

end ExpJet

end
end ConformalPhi4.Flow.FC.UV.Bulk

