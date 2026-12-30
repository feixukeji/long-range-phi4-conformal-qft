/-
参数固定、区域变大的一族模型：定理 F 的全部数值前提（`Un`）对同一个 `K` 成立。
-/
import ConformalPhi4.FamB

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

/-- 区域的几何与势能的上界：只有常数 `cM`、`cu`。 -/
structure GmB {s : SD} {v : VB s} (g : Gm s) (w : V0d v g) (cM cu : ℝ) : Prop where
  ρ1 : 1 ≤ g.ρ₀
  hMc : (g.Mc : ℝ) ≤ cM * g.ρ₀
  hJ : (s.L : ℝ) ^ g.J ≤ g.ρ₀
  hR : (g.M : ℝ) + 1 ≤ g.Rg
  cVu : w.cV ≤ cu
  up : ∀ x, x.lev = 0 → ∀ φ, w.V0 x φ ≤ cu * (1 + Md.q4 x φ)

open Classical in
section

variable {s : SD} {v : VB s} {g : Gm s} {w : V0d v g} {cM cu : ℝ} (B : GmB g w cM cu)

lemma q4_nonneg (x : Blk) (φ : Sm) : 0 ≤ Md.q4 x φ := integral_nonneg fun y => by positivity

include B in
lemma GmB.cM0 : 0 < cM := by
  have h1 := B.hMc; have h2 := B.ρ1; have h3 := g.hMc
  have h4 : (1 : ℝ) ≤ g.ρ₀ := by exact_mod_cast h2
  have h5 : (1 : ℝ) ≤ g.Mc := by exact_mod_cast (by omega : 1 ≤ g.Mc)
  by_contra h6
  have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h6) (by linarith : (0 : ℝ) ≤ g.ρ₀)
  linarith

include B in
lemma GmB.n1 : 2 * (g.Mc : ℝ) + 1 ≤ 3 * cM * g.ρ₀ := by
  have h1 := B.hMc; have h3 := g.hMc
  have h5 : (1 : ℝ) ≤ g.Mc := by exact_mod_cast (by omega : 1 ≤ g.Mc)
  linarith

/-- 单位块的集合。 -/
noncomputable abbrev Bxs (g : Gm s) : Finset Blk := g.md.s.Bx.image (Blk.mk 0)

lemma mem_Bxs {x : Blk} (hx : x ∈ Bxs g) : x.lev = 0 ∧ ∀ k, |x.pos k| ≤ g.M := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
  exact ⟨rfl, fun k => abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 ha k))⟩

include B in
lemma GmB.Bx_card : ((Bxs g).card : ℝ) ≤ (3 * cM) ^ 3 * (g.ρ₀ : ℝ) ^ 3 := by
  have h1 : (Bxs g).card ≤ (2 * g.M + 1) ^ 3 := by
    refine Finset.card_image_le.trans (le_of_eq ?_)
    show (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(g.M : ℤ)) g.M).card = _
    rw [Fintype.card_piFinset]
    have : (Finset.Icc (-(g.M : ℤ)) g.M).card = 2 * g.M + 1 := by rw [Int.card_Icc]; omega
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rw [this]
  have h2 : (2 * (g.M : ℝ) + 1) ≤ 3 * cM * g.ρ₀ := by
    have h3 : (g.M : ℝ) ≤ g.Mc := by have := g.hMc; exact_mod_cast (by omega : g.M ≤ g.Mc)
    have := B.n1; linarith
  calc ((Bxs g).card : ℝ) ≤ (2 * (g.M : ℝ) + 1) ^ 3 := by exact_mod_cast h1
    _ ≤ (3 * cM * g.ρ₀) ^ 3 := pow_le_pow_left₀ (by positivity) h2 3
    _ = _ := by ring

include B in
lemma GmB.J1 : ((g.J : ℝ) + 1) ^ 2 ≤ g.ρ₀ := by
  have h1 := B.hJ
  have h2 : ((g.J : ℝ) + 1) ^ 2 ≤ (s.L : ℝ) ^ g.J := by
    have hL : (180 : ℝ) ≤ s.L := by exact_mod_cast s.large
    have h3 : (4 : ℝ) ^ g.J ≤ (s.L : ℝ) ^ g.J := pow_le_pow_left₀ (by norm_num) (by linarith) _
    have h4 : (g.J : ℝ) + 1 ≤ 2 ^ g.J := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := g.J))
    calc ((g.J : ℝ) + 1) ^ 2 ≤ (2 ^ g.J) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
      _ = 4 ^ g.J := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ _ := h3
  exact h2.trans h1

lemma Cl_le (s : SD) : (s.Cl.card : ℝ) ≤ ((s.J : ℝ) + 1) * (2 * (s.Mc : ℝ) + 1) ^ 3 := by
  have h1 : s.Cl.card ≤ (s.J + 1) * (2 * s.Mc + 1) ^ 3 := by
    refine Finset.card_image_le.trans (le_of_eq ?_)
    rw [Finset.card_product, Finset.card_range, Fintype.card_piFinset]
    have : (Finset.Icc (-(s.Mc : ℤ)) s.Mc).card = 2 * s.Mc + 1 := by rw [Int.card_Icc]; omega
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rw [this]
  exact_mod_cast h1

include B in
/-- 胞腔的个数。 -/
lemma GmB.Cl_J {J : ℕ} (hJ : J ≤ g.J) : ((J : ℝ) + 1) * (((g.md.lo J ∅).Cl.card : ℕ) : ℝ) ≤ (3 * cM) ^ 3 * (g.ρ₀ : ℝ) ^ 4 := by
  have h1 := Cl_le (g.md.lo J ∅)
  have e1 : (((g.md.lo J ∅).J : ℕ) : ℝ) = J := rfl
  have e2 : (((g.md.lo J ∅).Mc : ℕ) : ℝ) = g.Mc := rfl
  rw [e1, e2] at h1
  have hJ' : (J : ℝ) ≤ g.J := by exact_mod_cast hJ
  have hρ : (1 : ℝ) ≤ g.ρ₀ := by exact_mod_cast B.ρ1
  have hc := B.cM0
  have h2 : ((J : ℝ) + 1) ^ 2 ≤ g.ρ₀ := (pow_le_pow_left₀ (by positivity) (by linarith) 2).trans B.J1
  calc _ ≤ ((J : ℝ) + 1) * (((J : ℝ) + 1) * (2 * (g.Mc : ℝ) + 1) ^ 3) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ((J : ℝ) + 1) ^ 2 * (2 * (g.Mc : ℝ) + 1) ^ 3 := by ring
    _ ≤ g.ρ₀ * (3 * cM * g.ρ₀) ^ 3 := mul_le_mul h2 (pow_le_pow_left₀ (by positivity) B.n1 3) (by positivity) (by linarith)
    _ = _ := by ring

include B in
/-- **归一化常数的下界。** -/
theorem GmB.Z_lo (hcu : 0 ≤ cu) : Real.log (2 / Md.Zc w.vb) ≤ Real.log 2 + (3 * cM) ^ 3 * (g.ρ₀ : ℝ) ^ 3 * (cu + cu * (1 + Md.c4g s)) := by
  set m := g.md with hm
  have hZ := Md.Zc_pos w.vb
  have hc4 := Md.c4g_pos s
  set n : ℝ := ((Bxs g).card : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set a := n * (cu * (1 + Md.c4g s)) with ha
  have ha0 : 0 ≤ a := by positivity
  set H : m.Om → ℝ := fun u => ∑ x ∈ Bxs g, cu * (1 + Md.q4 x (m.φ u)) with hH
  have hH0 : ∀ u, 0 ≤ H u := fun u => Finset.sum_nonneg fun x _ => mul_nonneg hcu (by linarith [q4_nonneg x (m.φ u)])
  have hκ := w.vb.κ0
  -- 逐点
  have h1 : ∀ u, ENNReal.ofReal (w.vb.κc * (Real.exp (-a) * (1 + a))) ≤ m.WW₀ w.vb u + ENNReal.ofReal (w.vb.κc * Real.exp (-a)) * ENNReal.ofReal (H u) := fun u => by
    have h2 : Real.exp (-H u) ≤ w.vb.Gu (m.φ u) := by
      show _ ≤ ∏ x ∈ Bxs g, Real.exp (-w.V0 x (m.φ u))
      rw [← Real.exp_sum, Finset.sum_neg_distrib]
      exact Real.exp_le_exp.2 (neg_le_neg (Finset.sum_le_sum fun x hx => B.up x (mem_Bxs hx).1 _))
    have h3 : Real.exp (-a) * (1 + a) ≤ Real.exp (-H u) + Real.exp (-a) * H u := by
      have h4 := Real.add_one_le_exp (a - H u)
      have h5 : Real.exp (-H u) = Real.exp (-a) * Real.exp (a - H u) := by rw [← Real.exp_add]; congr 1; ring
      have := mul_le_mul_of_nonneg_left h4 (Real.exp_pos (-a)).le
      rw [h5]; linarith
    unfold Md.WW₀
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (mul_nonneg hκ.le (w.vb.Gu_pos _).le) (mul_nonneg (by positivity) (hH0 u))]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ w.vb.κc * (Real.exp (-H u) + Real.exp (-a) * H u) := mul_le_mul_of_nonneg_left h3 hκ.le
      _ ≤ w.vb.κc * (w.vb.Gu (m.φ u) + Real.exp (-a) * H u) := mul_le_mul_of_nonneg_left (by linarith) hκ.le
      _ = _ := by ring
  -- `∫ H ≤ a`
  have h2 : ∫⁻ u, ENNReal.ofReal (H u) ∂m.P ≤ ENNReal.ofReal a := by
    have e1 : ∀ u, ENNReal.ofReal (H u) ≤ ∑ x ∈ Bxs g, (ENNReal.ofReal cu + ENNReal.ofReal cu * ENNReal.ofReal (Md.q4 x (m.φ u))) := fun u => by
      rw [hH, ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg hcu (by linarith [q4_nonneg x (m.φ u)])]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [mul_add, mul_one, ← ENNReal.ofReal_mul hcu]; exact ENNReal.ofReal_add_le
    refine (lintegral_mono e1).trans ?_
    have mq : ∀ x, Measurable fun u => ENNReal.ofReal (Md.q4 x (m.φ u)) := fun x => by
      have hj : Measurable (Function.uncurry fun (u : m.Om) (y : E3) => (m.φ u : E3 → ℝ) y ^ 4) :=
        (joint_meas.comp ((m.φ_meas.comp measurable_fst).prodMk measurable_snd)).pow_const 4
      exact (hj.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Cq 1 x))).measurable.ennreal_ofReal
    rw [lintegral_finsetSum _ fun x _ => ((mq x).const_mul _).const_add _]
    have e2 : ∀ x ∈ Bxs g, ∫⁻ u, (ENNReal.ofReal cu + ENNReal.ofReal cu * ENNReal.ofReal (Md.q4 x (m.φ u))) ∂m.P ≤ ENNReal.ofReal (cu * (1 + Md.c4g s)) := fun x hx => by
      obtain ⟨a1, a2⟩ := mem_Bxs hx
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_const_mul _ (mq x), mul_add, mul_one, ENNReal.ofReal_add hcu (by positivity), ENNReal.ofReal_mul (q := Md.c4g s) hcu]
      refine add_le_add le_rfl (mul_le_mul_right (Md.q4_exp (m := m) fun y hy => ?_) _)
      refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (r := (g.M : ℝ) + 1 / 2) (by positivity)).2 fun k => ?_) (show (g.M : ℝ) + 1 / 2 < g.Rg by have := B.hR; linarith)
      have b1 : |y k - ctr 1 x k| ≤ ((1 : ℕ) : ℝ) ^ x.lev / 2 := hy k
      have b2 : ctr 1 x k = x.pos k := by simp [ctr]
      rw [b2, Nat.cast_one, one_pow] at b1
      have b3 : |((x.pos k : ℤ) : ℝ)| ≤ g.M := by exact_mod_cast a2 k
      have := abs_sub_abs_le_abs_sub (y k) ((x.pos k : ℤ) : ℝ)
      rw [Real.norm_eq_abs]; linarith
    refine (Finset.sum_le_card_nsmul _ _ _ e2).trans (le_of_eq ?_)
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have h3 : ENNReal.ofReal (w.vb.κc * (Real.exp (-a) * (1 + a))) ≤ ENNReal.ofReal (Md.Zc w.vb) + ENNReal.ofReal (w.vb.κc * Real.exp (-a)) * ENNReal.ofReal a := by
    calc _ = ∫⁻ _u : m.Om, ENNReal.ofReal (w.vb.κc * (Real.exp (-a) * (1 + a))) ∂m.P := by simp
      _ ≤ ∫⁻ u, (m.WW₀ w.vb u + ENNReal.ofReal (w.vb.κc * Real.exp (-a)) * ENNReal.ofReal (H u)) ∂m.P := lintegral_mono h1
      _ = ENNReal.ofReal (Md.Zc w.vb) + ENNReal.ofReal (w.vb.κc * Real.exp (-a)) * ∫⁻ u, ENNReal.ofReal (H u) ∂m.P := by
          rw [lintegral_add_left (m.WW₀_gw w.vb).meas, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, (m.WW₀_gw w.vb).ZZ_eq]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_right h2 _)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hZ.le (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  have h4 : w.vb.κc * Real.exp (-a) ≤ Md.Zc w.vb := by nlinarith
  have e5 : w.vb.κc = Real.exp (-(w.cV * n)) := rfl
  rw [e5, ← Real.exp_add] at h4
  have h5 : -(w.cV * n) + -a ≤ Real.log (Md.Zc w.vb) := (Real.le_log_iff_exp_le hZ).2 h4
  rw [Real.log_div two_ne_zero hZ.ne']
  have h6 : n * (cu + cu * (1 + Md.c4g s)) ≤ (3 * cM) ^ 3 * (g.ρ₀ : ℝ) ^ 3 * (cu + cu * (1 + Md.c4g s)) :=
    mul_le_mul_of_nonneg_right B.Bx_card (by positivity)
  have h7 : w.cV * n ≤ cu * n := mul_le_mul_of_nonneg_right B.cVu hn0
  have e6 : n * (cu + cu * (1 + Md.c4g s)) = cu * n + a := by rw [ha]; ring
  linarith

end

end FC

end Flow

end ConformalPhi4
