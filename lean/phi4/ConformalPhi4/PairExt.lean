/-
两组数据的 `exp(-Ṽ_L - ∑ z F)` 之差（抽取一步的前提）。
-/
import ConformalPhi4.PairPot
import ConformalPhi4.BulkFlow

open Finset MeasureTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling JetN PolFun ConformalPhi4.Lattice

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] {L : ℕ} {F : Fld 𝔽 L}

namespace FSp

variable {E : FSp F} {g₀ A : ℝ}

/-- 指数。 -/
noncomputable def expo (E : FSp F) (l : Blk) (g μ c : ℝ) (aQ : Finset Blk → E3 → Fin 6 → ℝ)
    (aR : Finset Blk → Blk → Fin 6 → ℝ) (z : Finset Blk → ℂ) (φ : 𝔽) : ℂ :=
  ((-∑ x ∈ kids L {l}, E.loc x (cV g μ c) φ : ℝ) : ℂ) + ∑ W ∈ sm L l, z W * ((E.Fl l (aQ W) (aR W) φ : ℝ) : ℂ)

set_option maxHeartbeats 1000000 in
/-- **`exp(-Ṽ_L - ∑ z F)` 之差。** -/
theorem F_diff (hB2 : E.B2) (hodd : Odd L) (j : ℕ) {R D K_S B ω₄ ω₁ : ℝ} (hg₀ : 0 < g₀) (A : ℝ) (n : ℕ) (hR : 0 ≤ R)
    (hD : 0 < D) (hKS : 0 ≤ K_S) (hS : ∀ x φ, F.p x φ ^ 2 ≤ K_S * (1 + F.Q x φ + E.q x φ)) (hB : 0 ≤ B)
    (hω₄ : 0 ≤ ω₄) (hω₁ : 0 ≤ ω₁) (hω₁B : ω₁ ≤ B) (hω₄B : ω₄ ≤ B) (hs : Fsm E g₀ R D K_S ω₄ ω₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : Blk), l.lev = j + 1 → ((kids L {l}).card : ℝ) ≤ D → ((sm L l).card : ℝ) ≤ D →
      ∀ (g μ c g' μ' c' δ : ℝ), 0 ≤ δ → Good g₀ A g μ c → Good g₀ A g' μ' c' → Near δ g μ c g' μ' c' →
      ∀ (aQ aQ' : Finset Blk → E3 → Fin 6 → ℝ) (aR aR' : Finset Blk → Blk → Fin 6 → ℝ),
      (∀ W ∈ sm L l, Fco (L := L) l (aQ W) (aR W) B ω₄ ω₁) → (∀ W ∈ sm L l, Fco (L := L) l (aQ' W) (aR' W) B ω₄ ω₁) →
      (∀ W ∈ sm L l, ∀ y ∈ cb l, ∀ i, |aQ W y i - aQ' W y i| ≤ δ) →
      (∀ W ∈ sm L l, ∀ x ∈ kids L {l}, ∀ i, |aR W x i - aR' W x i| ≤ δ) →
      ∀ z : Finset Blk → ℂ, (∀ W ∈ sm L l, ‖z W‖ ≤ R) → ∀ φ f : 𝔽, F.p l f ≤ 1 →
        Jn n (fun s : ℝ => Complex.exp (E.expo l g μ c aQ aR z (φ + s • f)) -
          Complex.exp (E.expo l g' μ' c' aQ' aR' z (φ + s • f))) 0 ≤ C * δ * F.G l φ := by
  have hh := E.h_pos
  have hκ := E.kap_nonneg
  have hCL := E.CL_nonneg
  obtain ⟨Cu, hCu, hup⟩ := FlC_upper (E := E) hodd (j := j) hg₀ hR hD.le hKS hS hB hω₄ hω₁ hω₁B hω₄B hs
  set d := E.dL with hd
  set D₁ : ℝ := 1 + (D + R * D * (1 + D)) * (E.CL * (1 + |A| + B) ^ d) with hD₁
  have hD₁0 : 0 ≤ D₁ := by positivity
  set c₂ := g₀ / 4 * E.h ^ 4 with hc₂
  have hc₂0 : 0 < c₂ := by positivity
  set η := min (c₂ / (E.kap + 1)) (3 / 4) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
  obtain ⟨C₂, hC₂, habs⟩ := hB2.absorb (2 * d) hη0
  set C₀ : ℝ := D * |Cst A g₀ E.h| + Cu with hC₀
  refine ⟨2 * ((D₁ + D₁ ^ 2) * 2 ^ (2 * d) * Real.exp C₀ * C₂ * 2), by positivity, ?_⟩
  intro l hl hK hsm g μ c g' μ' c' δ hδ hG hG' hN aQ aQ' aR aR' hF hF' hdQ hdR z hz φ f hf
  have hA := hG.A_nonneg
  set K := kids L {l} with hKdef
  have hupl : ∀ x ∈ K, up (L := L) x = l := fun x hx => by
    have h1 := (mem_kids hodd (i := j) (A := {l}) fun y hy => by rw [mem_singleton.1 hy, hl]).1 hx
    rwa [mem_singleton] at h1
  have hpl : ∀ ψ, ∀ x ∈ K, F.p x ψ ≤ F.p l ψ := fun ψ x hx => by
    have := F.p_up x ψ; rwa [hupl x hx] at this
  have hfx : ∀ x ∈ K, F.p x f ≤ 1 := fun x hx => (hpl f x hx).trans hf
  -- 复化的指数
  set AA : ℝ → ℝ → ℝ → (Finset Blk → E3 → Fin 6 → ℝ) → (Finset Blk → Blk → Fin 6 → ℝ) → ℂ → ℂ :=
    fun g μ c aQ aR ζ => -E.VC K g μ c φ f ζ + ∑ W ∈ sm L l, z W * E.FlC l (aQ W) (aR W) φ f ζ with hAA
  have hAr : ∀ g μ c aQ aR (s : ℝ), AA g μ c aQ aR s = E.expo l g μ c aQ aR z (φ + s • f) := by
    intro g μ c aQ aR s
    simp only [hAA, expo, VC_real, FlC_real]
    push_cast; rfl
  have hAe : ∀ {g μ c : ℝ} {aQ : Finset Blk → E3 → Fin 6 → ℝ} {aR : Finset Blk → Blk → Fin 6 → ℝ},
      Good g₀ A g μ c → (∀ W ∈ sm L l, Fco (L := L) l (aQ W) (aR W) B ω₄ ω₁) → Differentiable ℂ (AA g μ c aQ aR) := by
    intro g μ c aQ aR h1 h2
    exact (VC_entire hg₀ h1 K φ f).fun_neg.fun_add (Differentiable.fun_sum fun W hW =>
      (FlC_entire hB (h2 W hW) φ f).const_mul _)
  set t := E.qX K φ with ht
  have ht0 : 0 ≤ t := qX_nonneg K φ
  have hQ := F.Q_nonneg l φ
  set P := F.p l φ with hP
  have hP0 : 0 ≤ P := apply_nonneg _ _
  -- 下界
  have hlow : ∀ {g μ c : ℝ} {aQ : Finset Blk → E3 → Fin 6 → ℝ} {aR : Finset Blk → Blk → Fin 6 → ℝ},
      Good g₀ A g μ c → (∀ W ∈ sm L l, Fco (L := L) l (aQ W) (aR W) B ω₄ ω₁) → ∀ ζ : ℂ, ‖ζ‖ ≤ 2 →
        (AA g μ c aQ aR ζ).re ≤ C₀ - (c₂ * t - F.Q l φ / 4) := by
    intro g μ c aQ aR h1 h2 ζ hζ
    simp only [hAA]
    rw [Complex.add_re, Complex.neg_re, VC, Complex.re_sum]
    have e1 : 2 * c₂ * t - D * |Cst A g₀ E.h| ≤ ∑ x ∈ K, (E.locC x (cV g μ c) φ f ζ).re := by
      have e2 : 2 * c₂ * t - K.card * |Cst A g₀ E.h| ≤ ∑ x ∈ K, (E.locC x (cV g μ c) φ f ζ).re := by
        rw [ht, qX, mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
        refine sum_le_sum fun x hx => ?_
        have h3 := stab (E := E) hg₀ h1.lo h1.hi h1.c2 h1.c0 (φ := φ) (hfx x hx) hζ
        have := le_abs_self (Cst A g₀ E.h)
        rw [hc₂]; linarith
      have := mul_le_mul_of_nonneg_right hK (abs_nonneg (Cst A g₀ E.h))
      linarith
    have e3 : (∑ W ∈ sm L l, z W * E.FlC l (aQ W) (aR W) φ f ζ).re ≤ c₂ * t + F.Q l φ / 4 + Cu := by
      refine (Complex.re_le_norm _).trans ?_
      have e4 : ∀ W ∈ sm L l, ‖z W * E.FlC l (aQ W) (aR W) φ f ζ‖ ≤ (c₂ * t + F.Q l φ / 4 + Cu) / D := by
        intro W hW
        rw [norm_mul, le_div_iff₀ hD]
        have h3 := hup l hl hK (aQ W) (aR W) (h2 W hW) φ f hf ζ hζ
        have h4 := mul_le_mul_of_nonneg_right (hz W hW) (norm_nonneg (E.FlC l (aQ W) (aR W) φ f ζ))
        have h5 := mul_le_mul_of_nonneg_right h4 hD.le
        rw [← ht] at h3
        linarith
      refine (norm_sum_le_of_le _ e4).trans ?_
      rw [sum_const, nsmul_eq_mul, mul_div_assoc', div_le_iff₀ hD, mul_comm]
      exact mul_le_mul_of_nonneg_left hsm (by positivity)
    rw [hC₀]; linarith
  -- 差
  have hdif : ∀ ζ : ℂ, ‖ζ‖ ≤ 2 → ‖AA g μ c aQ aR ζ - AA g' μ' c' aQ' aR' ζ‖ ≤ D₁ * (1 + P + P) ^ d * δ := by
    intro ζ hζ
    set U := E.CL * (1 + |A| + B) ^ d * (1 + P + P) ^ d * δ with hU
    have hU0 : 0 ≤ U := by positivity
    have hgen : ∀ {x : Blk} {a a' : E3 → Fin 6 → ℝ} {B' : ℝ}, 0 ≤ B' → B' ≤ |A| + B → F.p x f ≤ 1 → F.p x φ ≤ P →
        Coef x a B' → Coef x a' B' → (∀ y ∈ cb x, ∀ i, |a y i - a' y i| ≤ δ) →
        ‖E.locC x a φ f ζ - E.locC x a' φ f ζ‖ ≤ U := by
      intro x a a' B' hB' hB'2 hfx' hpx ha ha' haa
      refine (locC_bds (E := E) hB' hδ ha ha' haa φ φ f hfx' ζ hζ).2.trans ?_
      rw [sub_self, map_zero, add_zero, hU]
      refine mul_le_mul_of_nonneg_right ?_ hδ
      rw [mul_assoc, ← mul_pow]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by have : 0 ≤ F.p x φ := apply_nonneg _ _
                                                             positivity) ?_ _) hCL
      nlinarith [mul_nonneg (abs_nonneg A) hP0, mul_nonneg hB hP0]
    have h1 : ‖E.VC K g μ c φ f ζ - E.VC K g' μ' c' φ f ζ‖ ≤ D * U := by
      rw [VC, VC, ← sum_sub_distrib]
      refine (norm_sum_le_of_le _ fun x hx => hgen hA (by rw [abs_of_nonneg hA]; linarith) (hfx x hx) (hpl φ x hx)
        (hG.coef hg₀ x) (hG'.coef hg₀ x) fun y _ i => near_cV hδ hN y i).trans ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hK hU0
    have h2 : ∀ W ∈ sm L l, ‖E.FlC l (aQ W) (aR W) φ f ζ - E.FlC l (aQ' W) (aR' W) φ f ζ‖ ≤ (1 + D) * U := by
      intro W hW
      have hBA : B ≤ |A| + B := by have := abs_nonneg A; linarith
      rw [FlC, FlC, add_sub_add_comm, ← sum_sub_distrib]
      refine (norm_add_le _ _).trans ((add_le_add (hgen hB hBA hf le_rfl (hF W hW).cQ (hF' W hW).cQ (hdQ W hW))
        (norm_sum_le_of_le _ fun x hx => hgen hB hBA (hfx x hx) (hpl φ x hx) (coR (hF W hW) hx) (coR (hF' W hW) hx)
          fun _ _ i => hdR W hW x hx i)).trans ?_)
      rw [sum_const, nsmul_eq_mul]
      have := mul_le_mul_of_nonneg_right hK hU0
      linarith
    have h3 : AA g μ c aQ aR ζ - AA g' μ' c' aQ' aR' ζ = -(E.VC K g μ c φ f ζ - E.VC K g' μ' c' φ f ζ) +
        ∑ W ∈ sm L l, z W * (E.FlC l (aQ W) (aR W) φ f ζ - E.FlC l (aQ' W) (aR' W) φ f ζ) := by
      simp only [hAA, mul_sub, sum_sub_distrib]; ring
    rw [h3]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    have h4 : ‖∑ W ∈ sm L l, z W * (E.FlC l (aQ W) (aR W) φ f ζ - E.FlC l (aQ' W) (aR' W) φ f ζ)‖ ≤
        D * (R * ((1 + D) * U)) := by
      refine (norm_sum_le_of_le _ fun W hW => (norm_mul _ _).le.trans (mul_le_mul (hz W hW) (h2 W hW)
        (norm_nonneg _) hR)).trans ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hsm (by positivity)
    refine (add_le_add h1 h4).trans ?_
    have h5 : 0 ≤ (1 + P + P) ^ d * δ := by positivity
    rw [hD₁, hU]; linarith
  have hexp : (1 + P) ^ (2 * d) ≤ C₂ * Real.exp (c₂ * t - F.Q l φ / 4) * F.G l φ := by
    refine (habs l φ).trans ?_
    rw [mul_assoc, Fld.G, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₂
    have h1 := mul_le_mul_of_nonneg_right (min_le_right (c₂ / (E.kap + 1)) (3 / 4)) hQ
    have h2 := mul_le_mul_of_nonneg_right (min_le_left (c₂ / (E.kap + 1)) (3 / 4)) (E.q_nonneg l φ)
    rw [← hη] at h1 h2
    have h3 : c₂ / (E.kap + 1) * E.q l φ ≤ c₂ * t := by
      rw [q_up hodd hl φ, ← ht, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hc₂0.le ht0]
    linarith
  have hG0 := F.G_pos l φ
  have hb : ∀ ζ : ℂ, ‖ζ‖ ≤ 2 → ‖Complex.exp (AA g μ c aQ aR ζ) - Complex.exp (AA g' μ' c' aQ' aR' ζ)‖ ≤
      (D₁ + D₁ ^ 2) * 2 ^ (2 * d) * Real.exp C₀ * C₂ * 2 * δ * F.G l φ := by
    intro ζ hζ
    have h1 := master (M := 1) (M' := 1) (s := 0) (D := δ) hP0 hP0 le_rfl hδ hD₁0 (by simp) (by simp)
      (by rw [norm_one]
          have h2 : 1 ≤ (1 + P + P) ^ d := one_le_pow₀ (by linarith)
          have h3 : 1 ≤ D₁ := by rw [hD₁]; exact le_add_of_nonneg_right (by positivity)
          nlinarith)
      (by rw [sub_self, norm_zero]; positivity) (hdif ζ hζ) (hlow hG hF ζ hζ) (hlow hG' hF' ζ hζ) hexp hexp
    rw [one_mul, one_mul, add_zero, one_pow, mul_one] at h1
    exact h1.trans (le_of_eq (by ring))
  have hj := Jn_entire (H := fun ζ => Complex.exp (AA g μ c aQ aR ζ) - Complex.exp (AA g' μ' c' aQ' aR' ζ))
    ((hAe hG hF).cexp.fun_sub (hAe hG' hF').cexp) (by positivity) hb n
  simp only [hAr] at hj
  exact hj.trans (le_of_eq (by ring))

end FSp

end Flow

end ConformalPhi4
