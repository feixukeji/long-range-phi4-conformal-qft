/-
命题 15.10 的第一步：势能由 `φ⁴` 能量控制；正则的场满足命题 15.5 的条件 `Reg`。
-/
import ConformalPhi4.CountAmp
import ConformalPhi4.MdlZ
import ConformalPhi4.PairPot

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Pointwise

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Jet JetN

section

variable {P : CPar} {L : ℕ}

lemma pw_repl (ν : Fin 3) (n : ℕ) (φ : Sm) : pw (List.replicate n ν) φ = ((pd ν : Module.End ℝ Sm) ^ n) φ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, pw_cons, ih, pow_succ', Module.End.mul_apply]

/-- 多重指标对应的字。 -/
def wd (α : Fin 3 → ℕ) : List (Fin 3) := List.replicate (α 0) 0 ++ (List.replicate (α 1) 1 ++ List.replicate (α 2) 2)

lemma wd_len (α : Fin 3 → ℕ) : (wd α).length = α 0 + α 1 + α 2 := by simp [wd]; ring

lemma pa_wd (α : Fin 3 → ℕ) (φ : Sm) : pa α φ = pw (wd α) φ := by
  rw [wd, pw_append, pw_append, pw_repl, pw_repl, pw_repl]; rfl

lemma cube_Cq (hL : 0 < L) {x : Blk} {y : E3} (hy : y ∈ cube x.pos) : (L : ℝ) ^ x.lev • y ∈ Cq L x := fun k => by
  have h1 := mem_cube.1 hy k
  have h2 : (0 : ℝ) < (L : ℝ) ^ x.lev := by have : (0 : ℝ) < L := by exact_mod_cast hL
                                            positivity
  have e : ((L : ℝ) ^ x.lev • y) k - (ctr L x k : ℝ) = (L : ℝ) ^ x.lev * (y k - x.pos k) := by
    simp only [ctr, Pi.smul_apply, smul_eq_mul]; push_cast; ring
  rw [e, abs_mul, abs_of_pos h2]; nlinarith

/-- 以块的边长为单位的导数。 -/
lemma lv_bd (hL : 0 < L) {x : Blk} {φ : Sm} {α : Fin 3 → ℕ} {M : ℝ}
    (h : ∀ y ∈ Cq L x, |(pw (wd α) φ : E3 → ℝ) y| ≤ M * ((L : ℝ) ^ x.lev) ^ (-(P.dφ + (wd α).length))) {y : E3} (hy : y ∈ cube x.pos) :
    |(pa α (lv P L x.lev φ) : E3 → ℝ) y| ≤ M := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hu : (0 : ℝ) < (L : ℝ) ^ x.lev := by positivity
  have h1 := h _ (cube_Cq hL hy)
  rw [lv, pa_scl, scl_apply, pa_wd, abs_mul, abs_of_pos (by positivity)]
  have e : (L : ℝ) ^ ((x.lev : ℝ) * P.dφ) = ((L : ℝ) ^ x.lev) ^ P.dφ := by
    rw [Real.rpow_mul hL'.le, Real.rpow_natCast]
  rw [e, ← wd_len]
  calc _ ≤ ((L : ℝ) ^ x.lev) ^ P.dφ * ((L : ℝ) ^ x.lev) ^ (wd α).length * (M * ((L : ℝ) ^ x.lev) ^ (-(P.dφ + (wd α).length))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = M := by
        rw [Real.rpow_neg hu.le, Real.rpow_add hu, Real.rpow_natCast]
        have := (Real.rpow_pos_of_pos hu P.dφ).ne'
        field_simp

/-- 能量换到块的单位。 -/
lemma cb_en (hL : Odd L) (x : Blk) (φ : Sm) : ∫ y in cb x, (fsp P L hL).evj x.lev y φ ^ 4 = en P.dφ L φ x := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL.pos
  have hu : (0 : ℝ) < (L : ℝ) ^ x.lev := pow_pos hL' _
  have e1 : (L : ℝ) ^ x.lev • cb x = Qh L x := by
    ext y
    rw [mem_smul_set_iff_inv_smul_mem₀ hu.ne']
    simp only [cb, Qh, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico, Pi.smul_apply, smul_eq_mul]
    refine forall_congr' fun k => and_congr ?_ ?_
    · rw [le_inv_mul_iff₀ hu]
    · rw [inv_mul_lt_iff₀ hu]
  have h1 := Measure.setIntegral_comp_smul (volume : Measure E3) (fun y : E3 => (φ : E3 → ℝ) y ^ 4) (cb x) hu.ne'
  rw [e1, fr3, abs_of_pos (by positivity)] at h1
  have h2 : ∀ y, (fsp P L hL).evj x.lev y φ ^ 4 = ((L : ℝ) ^ x.lev) ^ (4 * P.dφ) * (φ : E3 → ℝ) ((L : ℝ) ^ x.lev • y) ^ 4 := fun y => by
    show ((L : ℝ) ^ ((x.lev : ℝ) * P.dφ) * (φ : E3 → ℝ) ((L : ℝ) ^ x.lev • y)) ^ 4 = _
    rw [mul_pow]; congr 1
    rw [Real.rpow_mul hL'.le, Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hu.le]; congr 1; push_cast; ring
  simp only [h2]
  rw [integral_const_mul, h1, en, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [Real.rpow_sub hu, show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; rfl

variable {g₀ A₀ g μ c : ℝ}

lemma loc_val (hL : Odd L) (x : Blk) (φ : Sm) : (fsp P L hL).loc x (FSp.cV g μ c) φ =
    ∫ y in cb x, (g * (fsp P L hL).evj x.lev y φ ^ 4 + (μ - 6 * g * c) * (fsp P L hL).evj x.lev y φ ^ 2 + (3 * g * c ^ 2 - μ * c)) := by
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [FSp.cV, Matrix.cons_val]; ring

lemma evj_ct (hL : Odd L) (j : ℕ) (φ : Sm) : Continuous fun y : E3 => (fsp P L hL).evj j y φ := by
  show Continuous fun y : E3 => (L : ℝ) ^ ((j : ℝ) * P.dφ) * (φ : E3 → ℝ) ((L : ℝ) ^ j • y)
  exact ((sm_cont φ).comp (continuous_const_smul _)).const_mul _ |>.congr fun _ => rfl

lemma ct_cb {f : E3 → ℝ} (hf : Continuous f) (x : Blk) : IntegrableOn f (cb x) volume :=
  (hf.continuousOn.integrableOn_compact (cube_compact x.pos)).mono_set cb_sub_cube

/-- **势能的下界。** -/
theorem V_lo (hL : Odd L) (hg : 0 < g₀) (h : Good g₀ A₀ g μ c) (x : Blk) (φ : Sm) :
    g₀ / 2 * en P.dφ L φ x - (A₀ ^ 2 / (2 * g₀) + A₀) ≤ (fsp P L hL).loc x (FSp.cV g μ c) φ := by
  have hc := evj_ct (P := P) hL x.lev φ
  rw [loc_val, ← cb_en hL, ← integral_const_mul]
  have e : ∫ y in cb x, (g₀ / 2 * (fsp P L hL).evj x.lev y φ ^ 4 - (A₀ ^ 2 / (2 * g₀) + A₀)) =
      (∫ y in cb x, g₀ / 2 * (fsp P L hL).evj x.lev y φ ^ 4) - (A₀ ^ 2 / (2 * g₀) + A₀) := by
    have hi : IntegrableOn (fun y => g₀ / 2 * (fsp P L hL).evj x.lev y φ ^ 4) (cb x) volume := ct_cb ((hc.pow 4).const_mul _) x
    rw [integral_sub hi (integrable_const _), integral_const]; simp
  rw [← e]
  refine integral_mono (ct_cb (((hc.pow 4).const_mul _).sub continuous_const) x) (ct_cb ((((hc.pow 4).const_mul _).add ((hc.pow 2).const_mul _)).add continuous_const) x) fun y => ?_
  dsimp only
  set r := (fsp P L hL).evj x.lev y φ
  have h1 := (abs_le.1 h.c2).1
  have h2 := (abs_le.1 h.c0).1
  have h3 := h.lo
  have h4 : 0 ≤ (g₀ * r ^ 2 - A₀) ^ 2 / (2 * g₀) := by positivity
  have h5 : (g₀ * r ^ 2 - A₀) ^ 2 / (2 * g₀) = g₀ / 2 * r ^ 4 - A₀ * r ^ 2 + A₀ ^ 2 / (2 * g₀) := by field_simp; ring
  have h6 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ r ^ 4)
  have h7 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ r ^ 2)
  linarith

/-- **势能的上界。** -/
theorem V_up (hL : Odd L) (hg : 0 < g₀) (h : Good g₀ A₀ g μ c) (x : Blk) (φ : Sm) :
    (fsp P L hL).loc x (FSp.cV g μ c) φ ≤ 2 * A₀ * en P.dφ L φ x + 2 * A₀ := by
  have hc := evj_ct (P := P) hL x.lev φ
  rw [loc_val, ← cb_en hL, ← integral_const_mul]
  have e : ∫ y in cb x, (2 * A₀ * (fsp P L hL).evj x.lev y φ ^ 4 + 2 * A₀) =
      (∫ y in cb x, 2 * A₀ * (fsp P L hL).evj x.lev y φ ^ 4) + 2 * A₀ := by
    have hi : IntegrableOn (fun y => 2 * A₀ * (fsp P L hL).evj x.lev y φ ^ 4) (cb x) volume := ct_cb ((hc.pow 4).const_mul _) x
    rw [integral_add hi (integrable_const _), integral_const]; simp
  rw [← e]
  refine integral_mono (ct_cb ((((hc.pow 4).const_mul _).add ((hc.pow 2).const_mul _)).add continuous_const) x) (ct_cb (((hc.pow 4).const_mul _).add continuous_const) x) fun y => ?_
  dsimp only
  set r := (fsp P L hL).evj x.lev y φ
  have h1 := (abs_le.1 h.c2).2
  have h2 := (abs_le.1 h.c0).2
  have h3 := h.hi
  have h0 := h.A_nonneg
  have h6 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ r ^ 4)
  have h7 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ r ^ 2)
  have h8 : A₀ * r ^ 2 ≤ A₀ * (r ^ 4 + 1) := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (r ^ 2 - 1)]) h0
  linarith

/-- 正则的场的常数：`s` 是幅度，`q` 是导数，都以块的边长为单位。 -/
noncomputable def CReg (P : CPar) (A₀ s q : ℝ) : ℝ :=
  Real.exp (P.κ * ((mi P.σ).card * q ^ 2)) * (2 * Real.exp (10 * A₀ * s ^ 4 + FSp.Cup A₀ A₀ 0 A₀ 1 P.h))

/-- **正则的场满足命题 15.5 的条件。** -/
theorem G_exp (hL : Odd L) (hg : 0 < g₀) (h : Good g₀ A₀ g μ c) (x : Blk) {φ : Sm} {s q : ℝ} (hs : ∀ y ∈ Cq L x, |(φ : E3 → ℝ) y| ≤ s * ((L : ℝ) ^ x.lev) ^ (-P.dφ))
    (hq : ∀ l : List (Fin 3), l.length ≤ P.σ → 1 ≤ l.length → ∀ y ∈ Cq L x, |(pw l φ : E3 → ℝ) y| ≤ q * ((L : ℝ) ^ x.lev) ^ (-(P.dφ + l.length)))
    {f : Sm} (hf : (fld P L hL).p x f ≤ 1) :
    (fld P L hL).G x φ * J (fun t : ℝ => ((Real.exp ((fsp P L hL).loc x (FSp.cV g μ c) (φ + t • f)) : ℝ) : ℂ)) 0 ≤ CReg P A₀ s q := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL.pos
  have hu : (0 : ℝ) < (L : ℝ) ^ x.lev := pow_pos hL' _
  have h0 := h.A_nonneg
  have hh := hpos P
  -- 调节子
  have hG : (fld P L hL).G x φ ≤ Real.exp (P.κ * ((mi P.σ).card * q ^ 2)) := by
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ P.κ0)
    refine (Finset.sum_le_card_nsmul _ _ (q ^ 2) fun α hα => ?_).trans ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hα
      have h3 : 1 ≤ (wd α).length := by
        rw [wd_len]; by_contra h4
        refine h2 (funext fun k => ?_)
        have : α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0 := by omega
        fin_cases k
        exacts [this.1, this.2.1, this.2.2]
      have h4 : (wd α).length ≤ P.σ := by rw [wd_len]; exact mem_mi.1 h1
      have h5 : ∀ y ∈ cb x, (pa α (lv P L x.lev φ) : E3 → ℝ) y ^ 2 ≤ q ^ 2 := fun y hy => by
        have := lv_bd (P := P) hL.pos (α := α) (hq _ h4 h3) (cb_sub_cube hy)
        exact sq_le_sq' (by linarith [(abs_le.1 this).1]) (abs_le.1 this).2
      calc _ ≤ ∫ _y in cb x, q ^ 2 := setIntegral_mono_on (sq_int x _) (integrable_const _) (cb_meas x) h5
        _ = q ^ 2 := by rw [integral_const]; simp
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (sq_nonneg _)
  -- 势
  set B₀ := 10 * A₀ * s ^ 4 + FSp.Cup A₀ A₀ 0 A₀ 1 P.h with hB
  have hen : (fsp P L hL).h ^ 4 * (fsp P L hL).q x φ ≤ s ^ 4 := by
    rw [← FSp.quart_eq]
    have h5 : ∀ y ∈ cb x, (fsp P L hL).evj x.lev y φ ^ 4 ≤ s ^ 4 := fun y hy => by
      have h6 := lv_bd (P := P) (φ := φ) hL.pos (α := 0) (x := x) (M := s) (fun y hy => by
        have := hs y hy
        rw [show wd 0 = [] from rfl]; simpa using this) (cb_sub_cube hy)
      rw [pa_zero] at h6
      have h7 : |(fsp P L hL).evj x.lev y φ| ≤ s := h6
      calc _ = |(fsp P L hL).evj x.lev y φ| ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
        _ ≤ s ^ 4 := pow_le_pow_left₀ (abs_nonneg _) h7 4
    calc _ ≤ ∫ _y in cb x, s ^ 4 := setIntegral_mono_on (ct_cb ((evj_ct hL _ φ).pow 4) x) (integrable_const _) (cb_meas x) h5
      _ = s ^ 4 := by rw [integral_const]; simp
  have hup : ∀ z : ℂ, ‖z‖ ≤ 2 → ‖(fsp P L hL).locC x (FSp.cV g μ c) φ f z‖ ≤ B₀ := fun z hz => by
    have h1 := FSp.upper (E := fsp P L hL) (A4 := A₀) (A2 := A₀) (A1 := 0) (A0 := A₀) (η := 1) (h.coef hg x) h0
      (fun y _ => (h.coef hg x).bd y ‹_› 0) (fun y _ => (h.coef hg x).bd y ‹_› 1) (fun y _ => ⟨le_of_eq abs_zero, le_of_eq abs_zero, le_of_eq abs_zero⟩)
      (fun y _ => (h.coef hg x).bd y ‹_› 5) one_pos (φ := φ) hf hz
    refine h1.trans ?_
    have h2 := mul_le_mul_of_nonneg_left hen (by positivity : 0 ≤ 10 * A₀)
    have e : (fsp P L hL).h = P.h := rfl
    rw [e] at h2 ⊢
    rw [hB]; linarith
  have hE := (FSp.locC_entire (E := fsp P L hL) h0 (h.coef hg x) φ f).cexp
  have h1 := Jn_entire hE (M := Real.exp B₀) (Real.exp_pos _).le (fun z hz => by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.2 ((Complex.re_le_norm _).trans (hup z hz))) 2
  have h2 : (fun t : ℝ => ((Real.exp ((fsp P L hL).loc x (FSp.cV g μ c) (φ + t • f)) : ℝ) : ℂ)) = fun t : ℝ => Complex.exp ((fsp P L hL).locC x (FSp.cV g μ c) φ f t) := by
    funext t
    rw [FSp.loc_eq, Complex.ofReal_exp]
    exact congrArg Complex.exp (Shape.Tc_real _ φ f t).symm
  rw [h2]
  refine mul_le_mul hG (le_trans (le_of_eq ?_) h1) (J_nonneg _ _) (Real.exp_pos _).le
  rw [Jet.J, Jn, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [iteratedDeriv_succ, iteratedDeriv_zero, Nat.factorial]

end

end FC

end Flow

end ConformalPhi4
