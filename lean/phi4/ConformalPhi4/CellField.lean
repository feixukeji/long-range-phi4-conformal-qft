/-
§15.3：胞腔的场 `I_c ξ` 与它的范数 `ω_c`。

* `om`：`ω_c = Σ_{|l| ≤ N} u^{Δ+|l|} ∫ |∂₀∂₁∂₂ ∂^l I_c ξ|`，`u = L^i`；
* `om_bd`：`|∂^l I_c ξ| ≤ ω_c u^{-Δ-|l|}`；
* `om_exp`：`E e^{λ₀ ω_c²} ≤ 2n`，`λ₀`、`n` 只依赖 `L`、`N`（文稿用 Fernique 定理，这里用 Jensen 不等式）；
* `om_tail`：`ln E e^{(λ₀/2) ω² 1_{ω>ϱ}} ≤ 2n e^{-λ₀ϱ²/2}`。
-/
import ConformalPhi4.SmBd
import Mathlib.Algebra.Order.Chebyshev

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal

/-- 长度 `≤ n` 的字。 -/
def wds (n : ℕ) : Finset (List (Fin 3)) := (Finset.range (n + 1)).biUnion fun k => Finset.univ.image (List.ofFn : (Fin k → Fin 3) → List (Fin 3))

lemma mem_wds {n : ℕ} {l : List (Fin 3)} : l ∈ wds n ↔ l.length ≤ n := by
  simp only [wds, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk, w, rfl⟩; rw [List.length_ofFn]; omega
  · intro h; exact ⟨l.length, by omega, l.get, List.ofFn_get l⟩

lemma pw_meas (l : List (Fin 3)) : Measurable (pw l) := by
  induction l with
  | nil => exact measurable_id
  | cons ν l ih =>
    have : ⇑(pw (ν :: l)) = fun φ => pd ν (pw l φ) := funext fun φ => rfl
    rw [this]; exact (pd_meas ν).comp ih

/-- `(φ, x) ↦ ∂^l φ (x)` 联合可测。 -/
lemma pw_joint (l : List (Fin 3)) : Measurable fun q : Sm × E3 => (pw l q.1 : E3 → ℝ) q.2 :=
  joint_meas.comp (((pw_meas l).comp measurable_fst).prodMk measurable_snd)

lemma Nl_meas (l : List (Fin 3)) : Measurable (Nl l) := (pw_joint (d3 ++ l)).enorm.lintegral_prod_right'

/-- `exp(κ t²)` 的 Jensen 不等式。 -/
lemma jen {S : Set E3} (hS : MeasurableSet S) {v : ℝ} (hv : 0 < v) (hv' : volume S = ENNReal.ofReal v) {X : E3 → ℝ} {κ : ℝ} (hκ : 0 ≤ κ)
    (hX : IntegrableOn X S) (hE : IntegrableOn (fun x => Real.exp (κ * X x ^ 2)) S) :
    Real.exp (κ * ((∫ x in S, X x) / v) ^ 2) * v ≤ ∫ x in S, Real.exp (κ * X x ^ 2) := by
  set t := (∫ x in S, X x) / v with ht
  have hc : IntegrableOn (fun _ : E3 => (1 : ℝ)) S := integrableOn_const (by rw [hv']; exact ENNReal.ofReal_ne_top)
  have h1 : ∀ s, Real.exp (κ * t ^ 2) * (1 + 2 * κ * t * (s - t)) ≤ Real.exp (κ * s ^ 2) := fun s => by
    have h2 : Real.exp (κ * s ^ 2) = Real.exp (κ * t ^ 2) * Real.exp (κ * s ^ 2 - κ * t ^ 2) := by rw [← Real.exp_add]; congr 1; ring
    rw [h2]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (Real.add_one_le_exp _)) (Real.exp_pos _).le
    nlinarith [mul_nonneg hκ (sq_nonneg (s - t))]
  have hI : IntegrableOn (fun x => Real.exp (κ * t ^ 2) * (1 + 2 * κ * t * (X x - t))) S := by
    have : (fun x => Real.exp (κ * t ^ 2) * (1 + 2 * κ * t * (X x - t))) =
        fun x => Real.exp (κ * t ^ 2) * ((1 - 2 * κ * t * t) * 1 + 2 * κ * t * X x) := by funext x; ring
    rw [this]; exact ((hc.const_mul _).add (hX.const_mul _)).const_mul _
  refine le_trans (le_of_eq ?_) (setIntegral_mono_on hI hE hS fun x _ => h1 (X x))
  have e : (fun x => Real.exp (κ * t ^ 2) * (1 + 2 * κ * t * (X x - t))) =
        fun x => Real.exp (κ * t ^ 2) * ((1 - 2 * κ * t * t) * 1 + 2 * κ * t * X x) := by funext x; ring
  rw [e, integral_const_mul]
  have e2 : ∫ x in S, ((1 - 2 * κ * t * t) * 1 + 2 * κ * t * X x) = (1 - 2 * κ * t * t) * v + 2 * κ * t * ∫ x in S, X x := by
    have := integral_add (hc.const_mul (1 - 2 * κ * t * t)) (hX.const_mul (2 * κ * t))
    rw [this, integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul, mul_one, Measure.real, hv', ENNReal.toReal_ofReal hv.le]
  have e3 : ∫ x in S, X x = t * v := by rw [ht]; field_simp
  rw [e2, e3]; ring

instance : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

instance : TopologicalSpace.SeparableSpace CD.HW := by
  have : SecondCountableTopology (Lp ℝ 2 (volume : Measure (ℝ × E3))) := Lp.SecondCountableTopology
  exact TopologicalSpace.SecondCountableTopology.to_separableSpace

/-- 白噪声空间的 Parseval 框架。 -/
noncomputable def fb : ℕ → CD.HW := (ex_frame CD.HW).choose
lemma fb_par (v : CD.HW) : HasSum (fun n => ⟪fb n, v⟫ ^ 2) (‖v‖ ^ 2) := (ex_frame CD.HW).choose_spec v

namespace CD

variable (D : CD) {L : ℕ}

open Classical in
/-- 胞腔的高斯场的数据。 -/
noncomputable def GG (L : ℕ) (c : Blk) : GF HW :=
  ⟨fb, fb_par, if hL : 0 < L then D.ker hL c else ⟨fun _ => 0, contDiff_const, HasCompactSupport.zero⟩⟩

lemma GG_K (hL : 0 < L) (c : Blk) : (D.GG L c).K = D.ker hL c := dif_pos hL

/-- 胞腔的场。 -/
noncomputable def Ic (L : ℕ) (c : Blk) (ξ : Xc) : Sm := (D.GG L c).I ξ

lemma Ic_meas (c : Blk) : Measurable (D.Ic L c) := (D.GG L c).I_meas

lemma Ic_supp (hL : 0 < L) (c : Blk) (ξ : Xc) {x : E3} (hx : x ∉ Bc L c) : (D.Ic L c ξ : E3 → ℝ) x = 0 := by
  refine (D.GG L c).I_supp ?_
  rw [D.GG_K hL]
  show (D.dm hL c).L [] x = 0
  rw [Dm.L, MemLp.toLp_congr ((D.dm hL c).mem [] x) (MemLp.zero' : MemLp (fun _ : ℝ × E3 => (0 : ℝ)) 2 volume)
    (ae_of_all _ fun p => D.Sc_supp hL c p hx)]
  exact MemLp.toLp_zero _

/-- `L^i`。 -/
noncomputable abbrev uu (L : ℕ) (c : Blk) : ℝ := (L : ℝ) ^ c.lev

/-- **`ω_c`。** -/
noncomputable def om (L N : ℕ) (c : Blk) (ξ : Xc) : ℝ := ∑ l ∈ wds N, uu L c ^ (D.Δ + l.length) * (Nl l (D.Ic L c ξ)).toReal

lemma om_nonneg (N : ℕ) (c : Blk) (ξ : Xc) : 0 ≤ D.om L N c ξ :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.rpow_nonneg (by positivity) _) ENNReal.toReal_nonneg

lemma om_meas (N : ℕ) (c : Blk) : Measurable (D.om L N c) :=
  Finset.measurable_sum _ fun l _ => (((Nl_meas l).comp (D.Ic_meas c)).ennreal_toReal).const_mul _

/-- `|∂^l I_c ξ| ≤ ω_c u^{-Δ-|l|}`。 -/
theorem om_bd (hL : 0 < L) (N : ℕ) (c : Blk) (ξ : Xc) : Bdd univ N (uu L c ^ (-D.Δ) * D.om L N c ξ) (uu L c)⁻¹ (D.Ic L c ξ) := fun l hl x _ => by
  have hu : 0 < uu L c := by have : (0 : ℝ) < L := by exact_mod_cast hL
                             positivity
  have h1 := sup_Nl ((D.GG L c).I_cpt ξ) l x
  have h2 : |(pw l (D.Ic L c ξ) : E3 → ℝ) x| ≤ (Nl l (D.Ic L c ξ)).toReal := by
    rw [Real.enorm_eq_ofReal_abs] at h1
    exact (ENNReal.ofReal_le_iff_le_toReal (Nl_fin ((D.GG L c).I_cpt ξ) l)).1 h1
  have h3 : uu L c ^ (D.Δ + l.length) * (Nl l (D.Ic L c ξ)).toReal ≤ D.om L N c ξ :=
    Finset.single_le_sum (f := fun l : List (Fin 3) => uu L c ^ (D.Δ + l.length) * (Nl l (D.Ic L c ξ)).toReal)
      (fun _ _ => mul_nonneg (Real.rpow_nonneg hu.le _) ENNReal.toReal_nonneg) (mem_wds.2 hl)
  have h4 : uu L c ^ (-D.Δ) * (uu L c)⁻¹ ^ l.length * uu L c ^ (D.Δ + l.length) = 1 := by
    rw [Real.rpow_add hu, Real.rpow_neg hu.le, Real.rpow_natCast]
    have h6 := Real.rpow_pos_of_pos hu D.Δ
    have h7 : (uu L c)⁻¹ ^ l.length * uu L c ^ l.length = 1 := by rw [← mul_pow, inv_mul_cancel₀ hu.ne', one_pow]
    calc _ = ((uu L c ^ D.Δ)⁻¹ * uu L c ^ D.Δ) * ((uu L c)⁻¹ ^ l.length * uu L c ^ l.length) := by ring
      _ = 1 := by rw [h7, inv_mul_cancel₀ h6.ne', one_mul]
  have h5 : 0 ≤ uu L c ^ (-D.Δ) * (uu L c)⁻¹ ^ l.length := by positivity
  calc _ ≤ (Nl l (D.Ic L c ξ)).toReal := h2
    _ = uu L c ^ (-D.Δ) * (uu L c)⁻¹ ^ l.length * (uu L c ^ (D.Δ + l.length) * (Nl l (D.Ic L c ξ)).toReal) := by rw [← mul_assoc, h4, one_mul]
    _ ≤ uu L c ^ (-D.Δ) * (uu L c)⁻¹ ^ l.length * D.om L N c ξ := mul_le_mul_of_nonneg_left h3 h5
    _ = _ := by ring

/-! ### 指数矩 -/

/-- 被积函数 `Y = Σ_l u^{Δ+|l|+3} |∂₀∂₁∂₂∂^l I_c ξ|`。 -/
noncomputable def Yy (L N : ℕ) (c : Blk) (ξ : Xc) (x : E3) : ℝ := ∑ l ∈ wds N, uu L c ^ (D.Δ + l.length + 3) * |(pw (d3 ++ l) (D.Ic L c ξ) : E3 → ℝ) x|

lemma Yy_cont (N : ℕ) (c : Blk) (ξ : Xc) : Continuous (D.Yy L N c ξ) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (sm_cont _).abs

lemma Bc_vol (c : Blk) : volume (Bc L c) = ENNReal.ofReal ((2 * Rc L c.lev) ^ 3) := by
  unfold Bc
  rw [volume_pi_pi]
  have : ∀ k : Fin 3, volume (Icc ((ctr L c k : ℝ) - Rc L c.lev) ((ctr L c k : ℝ) + Rc L c.lev)) = ENNReal.ofReal (2 * Rc L c.lev) := fun k => by
    rw [Real.volume_Icc]; congr 1; ring
  simp only [this]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by unfold Rc; positivity)]

lemma Rc_le (hL : 3 ≤ L) (i : ℕ) : 2 * Rc L i ≤ L * (L : ℝ) ^ i := by
  have hL' : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hu : (1 : ℝ) ≤ (L : ℝ) ^ i := one_le_pow₀ (by linarith)
  unfold Rc; rw [pow_succ]; nlinarith

lemma Rc_pos (i : ℕ) : 0 < Rc L i := by unfold Rc; positivity

lemma om_int (hL : 0 < L) (N : ℕ) (c : Blk) (ξ : Xc) : D.om L N c ξ = (∫ x in Bc L c, D.Yy L N c ξ x) / uu L c ^ 3 := by
  have hu : 0 < uu L c := by have : (0 : ℝ) < L := by exact_mod_cast hL
                             positivity
  have hcl : IsClosed (Bc L c) := (Bc_cpt c).isClosed
  unfold Yy
  have hi : ∀ l : List (Fin 3), Integrable (fun x => |(pw (d3 ++ l) (D.Ic L c ξ) : E3 → ℝ) x|) volume := fun l =>
    ((sm_cont _).integrable_of_hasCompactSupport (pw_cpt ((D.GG L c).I_cpt ξ) _)).abs
  rw [integral_finsetSum _ fun l _ => ((hi l).integrableOn.const_mul _), Finset.sum_div, om]
  refine Finset.sum_congr rfl fun l _ => ?_
  have e1 : (Nl l (D.Ic L c ξ)).toReal = ∫ x in Bc L c, |(pw (d3 ++ l) (D.Ic L c ξ) : E3 → ℝ) x| := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [pw_loc hcl.isOpen_compl (fun y hy => D.Ic_supp hL c ξ hy) _ x hx, abs_zero]]
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _) (hi l).aestronglyMeasurable, Nl]
    congr 1
    exact lintegral_congr fun x => by rw [Real.enorm_eq_ofReal_abs]
  rw [e1, integral_const_mul, Real.rpow_add hu _ 3, show uu L c ^ (3 : ℝ) = uu L c ^ 3 by rw [← Real.rpow_natCast]; norm_num]
  field_simp

/-- `n`。 -/
noncomputable def nw (N : ℕ) : ℝ := ((wds N).card : ℝ)

lemma nw_pos (N : ℕ) : 0 < nw N := by
  unfold nw; exact_mod_cast Finset.card_pos.2 ⟨[], mem_wds.2 (Nat.zero_le _)⟩

/-- `λ₀`。 -/
noncomputable def lam0 (L N : ℕ) : ℝ := (4 * (L : ℝ) ^ 6 * nw N ^ 2 * (1 + ∑ l ∈ wds N, D.Ck L (d3 ++ l) ^ 2))⁻¹

lemma lam0_pos (hL : 0 < L) (N : ℕ) : 0 < D.lam0 L N := by
  have := nw_pos N
  have h2 : 0 ≤ ∑ l ∈ wds N, D.Ck L (d3 ++ l) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have : (0 : ℝ) < L := by exact_mod_cast hL
  unfold lam0; positivity

lemma exp_sum_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (t : ι → ℝ) : Real.exp (∑ i ∈ s, t i) ≤ ∑ i ∈ s, Real.exp (s.card * t i) := by
  obtain ⟨m, hm, hm'⟩ := s.exists_max_image t hs
  refine le_trans (Real.exp_le_exp.2 ?_) (Finset.single_le_sum (f := fun i => Real.exp (s.card * t i)) (fun _ _ => (Real.exp_pos _).le) hm)
  calc ∑ i ∈ s, t i ≤ ∑ _i ∈ s, t m := Finset.sum_le_sum fun i hi => hm' i hi
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

lemma Yy_sq (N : ℕ) (c : Blk) (ξ : Xc) (x : E3) {κ : ℝ} (hκ : 0 ≤ κ) : Real.exp (κ * D.Yy L N c ξ x ^ 2) ≤
    ∑ l ∈ wds N, Real.exp (κ * nw N ^ 2 * (uu L c ^ (D.Δ + l.length + 3)) ^ 2 * (pw (d3 ++ l) (D.Ic L c ξ) : E3 → ℝ) x ^ 2) := by
  have h1 : D.Yy L N c ξ x ^ 2 ≤ nw N * ∑ l ∈ wds N, (uu L c ^ (D.Δ + l.length + 3) * |(pw (d3 ++ l) (D.Ic L c ξ) : E3 → ℝ) x|) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  refine (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h1 hκ)).trans ?_
  rw [← mul_assoc, Finset.mul_sum]
  refine (exp_sum_le (wds N) ⟨[], mem_wds.2 (Nat.zero_le _)⟩ _).trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_))
  congr 1
  rw [mul_pow, sq_abs]; unfold nw; ring

lemma I_mom (hL : 1 < L) (N : ℕ) (c : Blk) (x : E3) {l : List (Fin 3)} (hl : l ∈ wds N) :
    ∫⁻ ξ, ENNReal.ofReal (Real.exp (D.lam0 L N * ((L : ℝ) ^ 3) ^ 2 * nw N ^ 2 * (uu L c ^ (D.Δ + l.length + 3)) ^ 2 *
      (pw (d3 ++ l) (D.Ic L c ξ) : E3 → ℝ) x ^ 2)) ∂(stdγ ℕ) ≤ 2 := by
  have hL0 : 0 < L := by omega
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL0
  have hu : 0 < uu L c := by positivity
  have h0 := D.lam0_pos hL0 N
  have hn := nw_pos N
  refine (D.GG L c).I_exp (d3 ++ l) x (by positivity) ?_
  rw [D.GG_K hL0]
  have h1 := D.cell_bd hL c (d3 ++ l) x
  have hlen : ((d3 ++ l).length : ℝ) = l.length + 3 := by rw [List.length_append]; push_cast; simp [add_comm]
  rw [hlen] at h1
  set k := ‖((D.ker hL0 c).Dw (d3 ++ l)).k x‖ with hk
  set S := ∑ l ∈ wds N, D.Ck L (d3 ++ l) ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : uu L c ^ (D.Δ + l.length + 3) * k ≤ D.Ck L (d3 ++ l) := by
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
    rw [mul_left_comm, ← Real.rpow_add hu, show D.Δ + l.length + 3 + -(D.Δ + (l.length + 3)) = 0 by ring, Real.rpow_zero, mul_one]
  have h3 : (uu L c ^ (D.Δ + l.length + 3) * k) ^ 2 ≤ S :=
    (pow_le_pow_left₀ (by positivity) h2 2).trans (Finset.single_le_sum (f := fun l => D.Ck L (d3 ++ l) ^ 2) (fun _ _ => sq_nonneg _) hl)
  calc D.lam0 L N * ((L : ℝ) ^ 3) ^ 2 * nw N ^ 2 * (uu L c ^ (D.Δ + l.length + 3)) ^ 2 * k ^ 2 =
        D.lam0 L N * ((L : ℝ) ^ 3) ^ 2 * nw N ^ 2 * (uu L c ^ (D.Δ + l.length + 3) * k) ^ 2 := by ring
    _ ≤ D.lam0 L N * ((L : ℝ) ^ 3) ^ 2 * nw N ^ 2 * (1 + S) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 1 / 4 := by unfold lam0; rw [← hS]; field_simp

/-- **指数矩。** -/
theorem om_exp (hL : 3 ≤ L) (N : ℕ) (c : Blk) :
    ∫⁻ ξ, ENNReal.ofReal (Real.exp (D.lam0 L N * D.om L N c ξ ^ 2)) ∂(stdγ ℕ) ≤ ENNReal.ofReal (2 * nw N) := by
  have hL0 : 0 < L := by omega
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL0
  have hu : 0 < uu L c := by positivity
  have h0 := D.lam0_pos hL0 N
  have hn := nw_pos N
  set v : ℝ := (2 * Rc L c.lev) ^ 3 with hv
  have hv0 : 0 < v := by have := Rc_pos (L := L) c.lev; positivity
  have hSm : MeasurableSet (Bc L c) := (Bc_cpt c).isClosed.measurableSet
  have hvle : v / uu L c ^ 3 ≤ (L : ℝ) ^ 3 := by
    rw [div_le_iff₀ (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ (by have := Rc_pos (L := L) c.lev; positivity) (Rc_le hL c.lev) 3
  set κ : ℝ := D.lam0 L N * ((L : ℝ) ^ 3) ^ 2 with hκ
  have hκ0 : 0 ≤ κ := by positivity
  -- 逐点的 Jensen 不等式
  have h1 : ∀ ξ, ENNReal.ofReal (Real.exp (D.lam0 L N * D.om L N c ξ ^ 2)) ≤
      (ENNReal.ofReal v)⁻¹ * ∫⁻ x in Bc L c, ENNReal.ofReal (Real.exp (κ * D.Yy L N c ξ x ^ 2)) := fun ξ => by
    have hYc := D.Yy_cont (L := L) N c ξ
    have hEc : Continuous fun x => Real.exp (κ * D.Yy L N c ξ x ^ 2) := Real.continuous_exp.comp (continuous_const.mul (hYc.pow 2))
    have hY0 : 0 ≤ ∫ x in Bc L c, D.Yy L N c ξ x := integral_nonneg fun x => Finset.sum_nonneg fun _ _ => by positivity
    have h2 := jen hSm hv0 (Bc_vol c) hκ0 (hYc.continuousOn.integrableOn_compact (Bc_cpt c)) (hEc.continuousOn.integrableOn_compact (Bc_cpt c))
    have h3 : D.lam0 L N * D.om L N c ξ ^ 2 ≤ κ * ((∫ x in Bc L c, D.Yy L N c ξ x) / v) ^ 2 := by
      rw [D.om_int hL0, hκ, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ h0.le
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      set y := ∫ x in Bc L c, D.Yy L N c ξ x with hy
      calc y / uu L c ^ 3 = v / uu L c ^ 3 * (y / v) := by field_simp
        _ ≤ (L : ℝ) ^ 3 * (y / v) := mul_le_mul_of_nonneg_right hvle (by positivity)
    have h4 : Real.exp (D.lam0 L N * D.om L N c ξ ^ 2) ≤ v⁻¹ * ∫ x in Bc L c, Real.exp (κ * D.Yy L N c ξ x ^ 2) := by
      rw [inv_mul_eq_div, le_div_iff₀ hv0]
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h3) hv0.le).trans h2
    refine (ENNReal.ofReal_le_ofReal h4).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (inv_nonneg.2 hv0.le), ENNReal.ofReal_inv_of_pos hv0, ofReal_integral_eq_lintegral_ofReal
      (hEc.continuousOn.integrableOn_compact (Bc_cpt c)) (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  -- 联合可测
  have hYm : Measurable fun q : Xc × E3 => D.Yy L N c q.1 q.2 := by
    unfold Yy
    refine Finset.measurable_sum _ fun l _ => Measurable.const_mul ?_ _
    exact ((pw_joint (d3 ++ l)).comp (((D.Ic_meas c).comp measurable_fst).prodMk measurable_snd)).abs
  have hEm : Measurable fun q : Xc × E3 => ENNReal.ofReal (Real.exp (κ * D.Yy L N c q.1 q.2 ^ 2)) := by fun_prop
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_const_mul _ hEm.lintegral_prod_right', lintegral_lintegral_swap hEm.aemeasurable]
  have h2 : ∀ x, ∫⁻ ξ, ENNReal.ofReal (Real.exp (κ * D.Yy L N c ξ x ^ 2)) ∂(stdγ ℕ) ≤ ENNReal.ofReal (2 * nw N) := fun x => by
    have hm : ∀ l, Measurable fun ξ => ENNReal.ofReal (Real.exp (κ * nw N ^ 2 * (uu L c ^ (D.Δ + l.length + 3)) ^ 2 * (pw (d3 ++ l) (D.Ic L c ξ) : E3 → ℝ) x ^ 2)) := fun l => by
      have := (pw_joint (d3 ++ l)).comp ((D.Ic_meas (L := L) c).prodMk (measurable_const (a := x)))
      have h3 : Measurable fun ξ => (pw (d3 ++ l) (D.Ic L c ξ) : E3 → ℝ) x := this
      fun_prop
    calc _ ≤ ∫⁻ ξ, ∑ l ∈ wds N, ENNReal.ofReal (Real.exp (κ * nw N ^ 2 * (uu L c ^ (D.Δ + l.length + 3)) ^ 2 * (pw (d3 ++ l) (D.Ic L c ξ) : E3 → ℝ) x ^ 2)) ∂(stdγ ℕ) := by
          refine lintegral_mono fun ξ => ?_
          rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => (Real.exp_pos _).le]
          exact ENNReal.ofReal_le_ofReal (D.Yy_sq N c ξ x hκ0)
      _ = ∑ l ∈ wds N, ∫⁻ ξ, ENNReal.ofReal (Real.exp (κ * nw N ^ 2 * (uu L c ^ (D.Δ + l.length + 3)) ^ 2 * (pw (d3 ++ l) (D.Ic L c ξ) : E3 → ℝ) x ^ 2)) ∂(stdγ ℕ) :=
          lintegral_finsetSum _ fun l _ => hm l
      _ ≤ ∑ _l ∈ wds N, 2 := Finset.sum_le_sum fun l hl => D.I_mom (by omega) N c x hl
      _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by norm_num), mul_comm]
          unfold nw; rw [ENNReal.ofReal_natCast]; norm_num
  refine (mul_le_mul_right (lintegral_mono h2) _).trans ?_
  rw [setLIntegral_const, Bc_vol, ← hv, mul_comm (ENNReal.ofReal (2 * nw N)), ← mul_assoc, ENNReal.inv_mul_cancel (by simpa using hv0) ENNReal.ofReal_ne_top, one_mul]

end CD

end FC

end Flow

end ConformalPhi4
