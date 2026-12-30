/-
命题 15.10：一步的递推 `(1 + Ca) V(ρ₀) ≤ (Ca + 1/4) V(ρ') + R(ρ')`。
-/
import ConformalPhi4.EnK

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

open Classical in
section

variable {s : SD} {v : VB s} {b : Sm} {W : ((s.alg b).C → Yc) → ℝ≥0∞} {z : Pos} {ρ₀ ρ ρ' : ℕ}
variable (hW : Wt W) (hle : ∀ σ, W σ ≤ v.W0 b σ)

lemma Bs_nonneg : 0 ≤ Bs (s := s) b z ρ := Finset.sum_nonneg fun _ _ => sq_nonneg _
lemma B4_nonneg : 0 ≤ B4 (s := s) b z ρ := Finset.sum_nonneg fun _ _ => by have := s.L0; positivity

lemma Bs_mono (h : ρ ≤ ρ') : Bs (s := s) b z ρ ≤ Bs (s := s) b z ρ' := Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hQ => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hQ).1, InR_mono h (Finset.mem_filter.1 hQ).2⟩) fun _ _ _ => sq_nonneg _

lemma B4_mono (h : ρ ≤ ρ') : B4 (s := s) b z ρ ≤ B4 (s := s) b z ρ' := Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hQ => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hQ).1, InR_mono h (Finset.mem_filter.1 hQ).2⟩) fun _ _ _ => by have := s.L0; positivity

/-- 最粗的场的源只在区域中。 -/
lemma FQ_InR {K : SD.Cut s} (R : Rgn K z ρ) {P : Blk} (h : (SD.cpt K b).FQ P ≠ 0) : InR s.L z ρ P := by
  obtain ⟨y, hy⟩ : ∃ y, ((SD.cpt K b).FQ P : E3 → ℝ) y ≠ 0 := by
    by_contra h1; push Not at h1
    exact h (Subtype.ext (funext h1))
  obtain ⟨h1, h2⟩ := (SD.cpt K b).FQ_near hy
  refine InR_of fun k => ?_
  have h3 := h1 k
  have h4 := (norm_le_pi_norm (y - K.z) k).trans h2
  rw [Real.norm_eq_abs, Pi.sub_apply, R.hz] at h4
  have h5 := R.hρ
  have h6 : (s.L : ℝ) ^ s.J ≤ (s.L : ℝ) ^ (s.J + 1) := pw1 s (Nat.le_succ _)
  have h7 := pwp s
  have h8 : |y k - ctr s.L P k| ≤ (s.L : ℝ) ^ s.J := h3
  have h9 : |(ctr s.L P k : ℝ) - z k| ≤ |y k - ctr s.L P k| + |y k - z k| := by
    rw [abs_sub_comm (y k) (ctr s.L P k : ℝ)]; exact abs_sub_le _ _ _
  have h10 : |y k - z k| ≤ K.r₂ := h4
  linarith

lemma G3_le {K : SD.Cut s} (R : Rgn K z ρ) : G3 b K ≤ Bs (s := s) b z ρ := Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hQ => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hQ).1, FQ_InR R (Finset.mem_filter.1 hQ).2.1⟩) fun _ _ _ => sq_nonneg _

lemma U3_le {K : SD.Cut s} (R : Rgn K z ρ) : U3 b K ≤ B4 (s := s) b z ρ := by
  rw [U3, B4, ← Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ hQ => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hQ).1, FQ_InR R (Finset.mem_filter.1 hQ).2⟩) fun _ _ _ => by have := s.L0; positivity

variable (b) in
/-- 四次的项。 -/
noncomputable def f4 (w : ℝ) (c : (s.alg b).C) (y : Yc) : ℝ := w⁻¹ ^ 4 * ((s.L : ℝ) ^ (3 * c.1.lev))⁻¹ * s.D.om s.L (s.N + 2) c.1 y.1 ^ 4

lemma f4_nonneg {w : ℝ} (hw : 0 ≤ w) (c : (s.alg b).C) (y : Yc) : 0 ≤ f4 b w c y := by have := s.L0; unfold f4; positivity

lemma f4_int (w : ℝ) (c : (s.alg b).C) : Integrable (f4 b w c) γY := ((om_pow_int s.D (L3 s) (s.N + 2) c.1 4).comp_fst (stdγ ℕ)).const_mul _

lemma Kw0 (K : SD.Cut s) : 0 < K.w := (pwp s).trans_le K.w1

lemma f1_bd {K : SD.Cut s} (R : Rgn K z ρ) (hρ : ρ ≤ ρ') (σ : (s.alg b).C → Yc) : sE b K (fun _ => True) (f1 b K) σ ≤ sE b (K0 s) (InR s.L z ρ') (f4 b K.w) σ := by
  rw [sE_K (K := K0 s) (K' := K), sE, sE, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [if_pos trivial]
  by_cases h : (SD.cpt K b).Rg c.1
  · have h1 : InR s.L z ρ' c.1 := InR_mono hρ (InR_nm R ((Rg_near b (s.mem_Cl.1 c.2).1 h).trans (by have := pwp s; linarith)))
    rw [if_pos h1, f1, if_pos h]; exact le_rfl
  · rw [f1, if_neg h]
    split_ifs
    · exact f4_nonneg (Kw0 K).le _ _
    · exact le_rfl

variable (v) in
lemma kq_nonneg : 0 ≤ kq v := by
  have h1 := cg_nonneg (0 : Sm) (K0 s); have h2 := qϱ_pos (s := s); have h3 := lam_pos (s := s); have h4 := p2_pos (s := s); have h5 := A0_nonneg v; have h6 := c4_nonneg (s := s)
  unfold kq; positivity

lemma c3_nonneg (S : SM v) : 0 ≤ c3 v := by
  have h5 := A0_nonneg v; have h6 := c4_nonneg (s := s); have h7 := v.g0; have h8 := s.ϱ1
  have h9 : 0 ≤ v.β := v.se.β_nonneg
  unfold c3; positivity

lemma Rng_iff (h01 : ρ₀ ≤ ρ) (Q : Blk) : Rng s z ρ₀ ρ Q ∨ InR s.L z ρ₀ Q ↔ InR s.L z ρ Q := by
  constructor
  · rintro (h | h)
    · exact h.1
    · exact InR_mono h01 h
  · intro h; by_cases h2 : InR s.L z ρ₀ Q
    · exact Or.inr h2
    · exact Or.inl ⟨h, h2⟩

lemma split_sum {ι : Type*} (F : Finset ι) (g : ι → Blk) (f : ι → ℝ) (h01 : ρ₀ ≤ ρ) :
    ∑ c ∈ F.filter (fun c => Rng s z ρ₀ ρ (g c)), f c = ∑ c ∈ F.filter (fun c => InR s.L z ρ (g c)), f c - ∑ c ∈ F.filter (fun c => InR s.L z ρ₀ (g c)), f c := by
  rw [eq_sub_iff_add_eq, ← Finset.sum_union]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext c
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, ← and_or_left, Rng_iff h01]
  · refine Finset.disjoint_left.2 fun c h1 h2 => ?_
    exact (Finset.mem_filter.1 h1).2.2 (Finset.mem_filter.1 h2).2

lemma rng_hh (hW : Wt W) (K : SD.Cut s) (h01 : ρ₀ ≤ ρ) : ∫ σ, hh b K W (Rng s z ρ₀ ρ) σ ∂(νW b W) = aE b W z ρ - aE b W z ρ₀ := by
  rw [aE, aE, ← integral_sub (hh_ν hW _) (hh_ν hW _)]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  have h1 := hh_K (K := K) (K' := K0 s) hW (Rng s z ρ₀ ρ) σ
  have h2 := hh_eq b (K0 s) hW (Rng s z ρ₀ ρ) σ
  have h3 := hh_eq b (K0 s) hW (InR s.L z ρ) σ
  have h4 := hh_eq b (K0 s) hW (InR s.L z ρ₀) σ
  exact h1.trans (h2.trans ((split_sum _ _ _ h01).trans (congrArg₂ (· - ·) h3.symm h4.symm)))

lemma rng_ee (hW : Wt W) (hle : ∀ σ, W σ ≤ v.W0 b σ) (S : SM v) (K : SD.Cut s) (h01 : ρ₀ ≤ ρ) (hout : ∀ k, 2 * (|z k| + ρ + 1) ≤ s.ρ₀) :
    ∫ σ, ee b K (Rng s z ρ₀ ρ) σ ∂(νW b W) = eE b W z ρ - eE b W z ρ₀ := by
  rw [eE, eE, ← integral_sub (ee_i hW hle S hout _) (ee_i hW hle S (fun k => le_trans (by
    have : (ρ₀ : ℤ) ≤ ρ := by exact_mod_cast h01
    linarith) (hout k)) _)]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  have h1 := ee_K (b := b) (K := K) (K' := K0 s) (Rng s z ρ₀ ρ) σ
  exact h1.trans (split_sum (fin' (St b (K0 s)) σ) id _ h01)

lemma fg_E (hW : Wt W) (K : SD.Cut s) (h01 : ρ₀ ≤ ρ) {Y : ℝ} (n1 : ∫ σ, nn b (K0 s) (Rng s z ρ₀ ρ) σ ∂(νW b W) ≤ Y) :
    ∫ σ, sE b K (Rng s z ρ₀ ρ) (fg b K) σ ∂(νW b W) ≤ 2 / lam s * (aE b W z ρ - aE b W z ρ₀) + (2 * qϱ s / lam s + p2 s) * Y := by
  have hl := lam_pos (s := s); have hq := qϱ_pos (s := s); have hp := p2_pos (s := s)
  have j1 := sE_ν (b := b) (K := K0 s) hW (Rng s z ρ₀ ρ) (m1f_int (b := b))
  have j2 := sE_ν (b := b) (K := K0 s) hW (Rng s z ρ₀ ρ) (f2_int b)
  have a1 : ∫ σ, sE b K (Rng s z ρ₀ ρ) (fg b K) σ ∂(νW b W) ≤ ∫ σ, sE b (K0 s) (Rng s z ρ₀ ρ) (m1f b) σ ∂(νW b W) + ∫ σ, sE b (K0 s) (Rng s z ρ₀ ρ) (f2 b) σ ∂(νW b W) := by
    rw [← integral_add j1 j2]
    refine integral_mono (sE_ν hW _ (fg_int b K)) (j1.add j2) fun σ => ?_
    show sE b K _ _ σ ≤ sE b (K0 s) _ _ σ + sE b (K0 s) _ _ σ
    rw [sE_K (K := K) (K' := K0 s), sE, sE, sE, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun c _ => fg_le _ _
  have a2 := m1_bd (b := b) (K := K0 s) (W := W) hW (Rng s z ρ₀ ρ)
  have a3 := m2_bd (b := b) (K := K0 s) (W := W) hW (Rng s z ρ₀ ρ)
  rw [rng_hh hW (K0 s) h01] at a2
  set M1 := ∫ σ, sE b (K0 s) (Rng s z ρ₀ ρ) (m1f b) σ ∂(νW b W)
  have a5 : M1 ≤ 2 / lam s * (aE b W z ρ - aE b W z ρ₀) + 2 * qϱ s / lam s * Y := by
    have b1 : lam s / 2 * M1 ≤ (aE b W z ρ - aE b W z ρ₀) + qϱ s * Y := a2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left n1 hq.le))
    have : M1 = 2 / lam s * (lam s / 2 * M1) := by field_simp
    rw [this]
    calc _ ≤ 2 / lam s * ((aE b W z ρ - aE b W z ρ₀) + qϱ s * Y) := mul_le_mul_of_nonneg_left b1 (by positivity)
      _ = _ := by ring
  have a6 := a3.trans (mul_le_mul_of_nonneg_left n1 hp.le)
  linarith

/-- 递推的代数。 -/
lemma step_alg {a0 a1 a2 e0 e1 e2 x0 x2 l g A c3 cg qq pp c4 L6 n Z T B B4 L3 k c1' c2' Li D δ : ℝ} (hg : 0 < g) (hA : 0 ≤ A) (hl : 0 < l) (hcg : 0 ≤ cg)
    (hc3 : 0 ≤ c3) (hq : 0 ≤ qq) (hp : 0 ≤ pp) (hc4 : 0 ≤ c4) (hL6 : 1 ≤ L6) (hn : 0 ≤ n) (hZ : 0 ≤ Z) (hk : 0 ≤ k) (hc1 : 0 ≤ c1') (hc2 : 0 ≤ c2') (hLi : 0 ≤ Li)
    (a0' : 0 ≤ a0) (e0' : 0 ≤ e0) (x0' : 0 ≤ x0) (a01 : a0 ≤ a1) (a12 : a1 ≤ a2) (e01 : e0 ≤ e1) (e12 : e1 ≤ e2) (x02 : x0 ≤ x2)
    (hE : a0 + g / 2 * e0 ≤ a1 - a0 + 128 * A * (e1 - e0) + c3 * (L6 * x2 + n * Z) + cg * (2 / l * (a1 - a0) + (2 * qq / l + pp) * (L6 * x2 + n * Z) + B * Z) +
      2 * A * c4 * (T + pp * (L6 * x2 + n * Z) + B4 * Z) + Z * δ)
    (hX : x0 ≤ k * (2 * c1' / l * a2 + c1' * (2 * qq / l + pp) * (L6 * x2 + n * Z) + c2' * e2 + Li * x2 + L3 * B * Z) + D * Z)
    (hκ : (c3 + (cg * (2 * qq / l + pp) + 2 * A * c4 * pp)) * L6 + k * (2 * c1' / l + c1' * (2 * qq / l + pp) * L6 + 2 * c2' / g + Li) ≤ 1 / 4) :
    (1 + (1 + 2 * cg / l + 256 * A / g)) * (a0 + g / 2 * e0 + x0) ≤ ((1 + 2 * cg / l + 256 * A / g) + 1 / 4) * (a2 + g / 2 * e2 + x2) +
      ((n + (cg + k * L3) * B + 2 * A * c4 * B4 + D + δ) * Z + 2 * A * c4 * T) := by
  set P := 2 * cg / l with hP
  set Q := 256 * A / g with hQ
  have hP0 : 0 ≤ P := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  set u := 2 * qq / l + pp with hu
  have hu0 : 0 ≤ u := by positivity
  set c5 := 2 * c1' / l with hc5
  have hc5' : 0 ≤ c5 := by positivity
  have E1 : cg * (2 / l * (a1 - a0)) = P * (a1 - a0) := by rw [hP]; ring
  have E2 : 128 * A * (e1 - e0) = Q * (g / 2 * (e1 - e0)) := by rw [hQ]; field_simp; ring
  have E3 : 2 * c2' / g * (g / 2 * e2) = c2' * e2 := by field_simp
  set c6 := 2 * c2' / g with hc6
  have hc6' : 0 ≤ c6 := by positivity
  set κ := (c3 + (cg * u + 2 * A * c4 * pp)) * L6 + k * (c5 + c1' * u * L6 + c6 + Li) with hκ'
  have ha2 : 0 ≤ a2 := by linarith
  have he2 : 0 ≤ g / 2 * e2 := mul_nonneg (by positivity) (by linarith)
  have hx2 : 0 ≤ x2 := by linarith
  -- 小的部分
  set K1 := c3 + (cg * u + 2 * A * c4 * pp) with hK1
  have hK1' : 0 ≤ K1 := by positivity
  have s1 : K1 * n + k * (c1' * u) * n ≤ 1 / 4 * n := by
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hκ) hn
    have t1 : K1 ≤ K1 * L6 := le_mul_of_one_le_right hK1' hL6
    have t2 : k * (c1' * u) ≤ k * (c1' * u * L6) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hL6) hk
    have t3 : k * (c5 + c1' * u * L6 + c6 + Li) = k * (c1' * u * L6) + k * (c5 + c6 + Li) := by ring
    have t4 : 0 ≤ k * (c5 + c6 + Li) := by positivity
    rw [hκ', t3]; linarith
  have s2 : k * c5 * a2 ≤ 1 / 4 * a2 := mul_le_mul_of_nonneg_right (le_trans (by
    have t3 : k * (c5 + c1' * u * L6 + c6 + Li) = k * c5 + k * (c1' * u * L6 + c6 + Li) := by ring
    have t4 : 0 ≤ k * (c1' * u * L6 + c6 + Li) := by positivity
    have t5 : 0 ≤ K1 * L6 := by positivity
    rw [hκ', t3]; linarith) hκ) ha2
  have s3 : k * c6 * (g / 2 * e2) ≤ 1 / 4 * (g / 2 * e2) := mul_le_mul_of_nonneg_right (le_trans (by
    have t3 : k * (c5 + c1' * u * L6 + c6 + Li) = k * c6 + k * (c1' * u * L6 + c5 + Li) := by ring
    have t4 : 0 ≤ k * (c1' * u * L6 + c5 + Li) := by positivity
    have t5 : 0 ≤ K1 * L6 := by positivity
    rw [hκ', t3]; linarith) hκ) he2
  have s4 : (K1 * L6 + k * (c1' * u * L6 + Li)) * x2 ≤ 1 / 4 * x2 := mul_le_mul_of_nonneg_right (le_trans (by
    have t3 : k * (c5 + c1' * u * L6 + c6 + Li) = k * (c1' * u * L6 + Li) + k * (c5 + c6) := by ring
    have t4 : 0 ≤ k * (c5 + c6) := by positivity
    rw [hκ', t3]; linarith) hκ) hx2
  have s1' := mul_le_mul_of_nonneg_right s1 hZ
  have hnZ : 0 ≤ n * Z := mul_nonneg hn hZ
  -- 环上的差
  have d1 : (1 + P) * (a1 - a0) + Q * (g / 2 * (e1 - e0)) ≤ (1 + P + Q) * ((a2 - a0) + (g / 2 * e2 - g / 2 * e0) + (x2 - x0)) := by
    have u1 : (1 + P) * (a1 - a0) ≤ (1 + P + Q) * (a2 - a0) := mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
    have u2 : Q * (g / 2 * (e1 - e0)) ≤ (1 + P + Q) * (g / 2 * e2 - g / 2 * e0) := by
      rw [← mul_sub]
      exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (mul_nonneg (by positivity) (by linarith)) (by positivity)
    have u3 : 0 ≤ (1 + P + Q) * (x2 - x0) := mul_nonneg (by positivity) (by linarith)
    linarith
  have hE' : a0 + g / 2 * e0 ≤ (1 + P) * (a1 - a0) + Q * (g / 2 * (e1 - e0)) + K1 * L6 * x2 + K1 * n * Z + cg * B * Z + 2 * A * c4 * T + 2 * A * c4 * B4 * Z + Z * δ := by
    refine hE.trans (le_of_eq ?_)
    rw [← E2, hK1]
    linear_combination E1
  have hX' : x0 ≤ k * c5 * a2 + k * c6 * (g / 2 * e2) + k * (c1' * u * L6 + Li) * x2 + k * (c1' * u) * n * Z + k * L3 * B * Z + D * Z := by
    refine hX.trans (le_of_eq ?_)
    linear_combination (-k) * E3
  linarith

/-- **一步的递推。** -/
theorem step (hW : Wt W) (hle : ∀ σ, W σ ≤ v.W0 b σ) (S : SM v) {K : SD.Cut s} (hw : s1 s * (s.L : ℝ) ^ s.J ≤ K.w) (R : Rgn K z ρ) (I : Inn K z ρ₀ ρ)
    (hρ : ρ + 126 * s.L ^ (s.J + 1) ≤ ρ') (hout : ∀ k, 2 * (|z k| + ρ' + 1) ≤ s.ρ₀) :
    (1 + Ca v) * Vq v b W z ρ₀ ≤ (Ca v + 1 / 4) * Vq v b W z ρ' + Rq (v := v) b W z K.w ρ' (Fr W ∅ 0 - Fr (v.W0 b) ∅ 0) := by
  have := νW_fin b hW
  have H : EH v K := ⟨S.N1, S.Am0, hw, S.hC⟩
  have hL := s.L0; have hL1 := s.L1
  have hl := lam_pos (s := s); have hq := qϱ_pos (s := s); have hp := p2_pos (s := s)
  have hA := A0_nonneg v; have hc4 := c4_nonneg (s := s); have hg := v.g0
  have hcg := cg_nonneg (0 : Sm) (K0 s)
  have hc3 := c3_nonneg S
  have hZ := (Z0_pos b hW).le
  have h01 : ρ₀ ≤ ρ := I.le
  have h12 : ρ ≤ ρ' := by omega
  have hout0 : ∀ r : ℕ, r ≤ ρ' → ∀ k, 2 * (|z k| + r + 1) ≤ (s.ρ₀ : ℤ) := fun r hr k => le_trans (by
    have : (r : ℤ) ≤ ρ' := by exact_mod_cast hr
    linarith) (hout k)
  set Y := (s.L : ℝ) ^ 6 * xE b W z ρ' + nJ s ρ' * Z0 b W
  have hY0 : 0 ≤ Y := add_nonneg (mul_nonneg (by positivity) xE_nonneg) (mul_nonneg (nJ_nonneg _) hZ)
  have hpow : s.L ^ (s.J + 1) ≤ 126 * s.L ^ (s.J + 1) := by omega
  have n0 : ∫ σ, nn b (K0 s) (InR s.L z ρ) σ ∂(νW b W) ≤ Y := nn_E hW (by omega)
  have n1 : ∫ σ, nn b (K0 s) (Rng s z ρ₀ ρ) σ ∂(νW b W) ≤ Y := (integral_mono (nn_ν hW _) (nn_ν hW _) fun σ => nn_pmono (fun _ hq => hq.1) σ).trans n0
  have n2 : ∫ σ, nn b (K0 s) (InR s.L z (ρ + 2 * s.L ^ (s.J + 1))) σ ∂(νW b W) ≤ Y := nn_E hW (by omega)
  have t0 : ∫ σ, tt b K (InR s.L z ρ) σ ∂(νW b W) ≤ Y := by
    rw [integral_congr_ae (ae_of_all _ fun σ => tt_K (K := K) (K' := K0 s) _ σ)]
    exact tt_E hW (by omega)
  -- 大涨落
  have g1 := fg_E hW K h01 n1
  have g2 : ∫ σ, sE b K (InR s.L z (ρ + 2 * s.L ^ (s.J + 1))) (f2 b) σ ∂(νW b W) ≤ p2 s * Y := by
    rw [integral_congr_ae (ae_of_all _ fun σ => sE_K (K := K) (K' := K0 s) _ _ σ)]
    exact (m2_bd (b := b) (K := K0 s) (W := W) hW _).trans (mul_le_mul_of_nonneg_left n2 hp.le)
  have g3 : ∫ σ, sE b K (fun _ => True) (f1 b K) σ ∂(νW b W) ≤ T4 (s := s) b W z K.w ρ' :=
    integral_mono (sE_ν hW _ (f1_int b K)) (sE_ν hW _ (f4_int K.w)) fun σ => f1_bd R h12 σ
  have g4 : G3 b K * Z0 b W ≤ Bs (s := s) b z ρ' * Z0 b W := mul_le_mul_of_nonneg_right ((G3_le R).trans (Bs_mono h12)) hZ
  have g5 : U3 b K * Z0 b W ≤ B4 (s := s) b z ρ' * Z0 b W := mul_le_mul_of_nonneg_right ((U3_le R).trans (B4_mono h12)) hZ
  have e1 := E1 H R I hW hle
  rw [rng_hh hW K h01, rng_ee hW hle S K h01 (hout0 ρ h12), cg_const b K] at e1
  have e0a : ∫ σ, hh b K W (InR s.L z ρ₀) σ ∂(νW b W) = aE b W z ρ₀ := integral_congr_ae (ae_of_all _ fun σ => hh_K hW _ σ)
  have e0e : ∫ σ, ee b K (InR s.L z ρ₀) σ ∂(νW b W) = eE b W z ρ₀ := integral_congr_ae (ae_of_all _ fun σ => ee_K _ σ)
  rw [e0a, e0e] at e1
  have x1 := x_E (b := b) (z := z) (ρ₀ := ρ₀) (ρ := ρ + 125 * s.L ^ (s.J + 1)) hW hle S hout (by omega) (by omega)
  have hE : aE b W z ρ₀ + v.g₀ / 2 * eE b W z ρ₀ ≤ aE b W z ρ - aE b W z ρ₀ + 128 * v.A₀ * (eE b W z ρ - eE b W z ρ₀) + c3 v * Y +
      cg 0 (K0 s) * (2 / lam s * (aE b W z ρ - aE b W z ρ₀) + (2 * qϱ s / lam s + p2 s) * Y + Bs (s := s) b z ρ' * Z0 b W) +
      2 * v.A₀ * c4 s * (T4 (s := s) b W z K.w ρ' + p2 s * Y + B4 (s := s) b z ρ' * Z0 b W) + Z0 b W * (Fr W ∅ 0 - Fr (v.W0 b) ∅ 0) := by
    have u1 := mul_le_mul_of_nonneg_left t0 hc3
    have u2 := mul_le_mul_of_nonneg_left (add_le_add g1 g4) hcg
    have u3 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add g3 g2) g5) (by positivity : 0 ≤ 2 * v.A₀ * c4 s)
    linarith
  have hX : xE b W z ρ₀ ≤ 5 * 247 ^ 3 * (2 * (9 * ((s.L : ℝ) ^ 3 / s.ϱ ^ 2)) / lam s * aE b W z ρ' + 9 * ((s.L : ℝ) ^ 3 / s.ϱ ^ 2) * (2 * qϱ s / lam s + p2 s) * Y +
      16 * (s.L : ℝ) ^ 6 / s.Am ^ 4 * eE b W z ρ' + ((s.L : ℝ) ^ 3)⁻¹ * xE b W z ρ' + (s.L : ℝ) ^ 3 * Bs (s := s) b z ρ' * Z0 b W) + Dt s * Z0 b W :=
    x1.trans (le_of_eq (by ring))
  have hk : (c3 v + (cg 0 (K0 s) * (2 * qϱ s / lam s + p2 s) + 2 * v.A₀ * c4 s * p2 s)) * (s.L : ℝ) ^ 6 + 5 * 247 ^ 3 * (2 * (9 * ((s.L : ℝ) ^ 3 / s.ϱ ^ 2)) / lam s +
      9 * ((s.L : ℝ) ^ 3 / s.ϱ ^ 2) * (2 * qϱ s / lam s + p2 s) * (s.L : ℝ) ^ 6 + 2 * (16 * (s.L : ℝ) ^ 6 / s.Am ^ 4) / v.g₀ + ((s.L : ℝ) ^ 3)⁻¹) ≤ 1 / 4 :=
    le_trans (le_of_eq (by unfold κκ kq; ring)) S.hκ
  exact step_alg (k := 5 * 247 ^ 3) (c1' := 9 * ((s.L : ℝ) ^ 3 / s.ϱ ^ 2)) (c2' := 16 * (s.L : ℝ) ^ 6 / s.Am ^ 4) (Li := ((s.L : ℝ) ^ 3)⁻¹) hg hA hl hcg hc3 hq.le hp.le hc4 (one_le_pow₀ hL1.le) (nJ_nonneg _) hZ (by norm_num)
    (by positivity) (by positivity) (by positivity) aE_nonneg eE_nonneg xE_nonneg (aE_mono hW h01) (aE_mono hW h12) (eE_mono hW hle S (hout0 ρ h12) h01) (eE_mono hW hle S hout h12)
    (xE_mono hW (h01.trans h12)) hE hX hk

end

end FC

end Flow

end ConformalPhi4
