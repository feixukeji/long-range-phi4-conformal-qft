import ConformalPhi4.UV.Prefix.Rescale

/-! 用相同的两个背景比较振幅变换前后的调谐质量。
两端的方案、活动度空间的范数和估计常数都可以不同。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV
open DCutoff BMS Volume
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
variable {D : DCutoff} {ρ σ : Mollifier R3} {N : NoiseBasis ρ} {M : NoiseBasis σ}
    {P : Plan N} {Q : Plan M} {t : ℝ → ℝ}

lemma small_mass (u : ℝ) : ∀ᶠ e in 𝓝[>] (0:ℝ), u * e^2 ≤ 1/4 * e^(2-1/64:ℝ) := by
  simpa only [Real.rpow_two] using eventually_power_le u (p := 2) (q := 2-1/64)
    (show (0:ℝ) < 1/4 by norm_num) (by norm_num)

lemma unscale_abs {b lo m R : ℝ} (hl : 0 < lo) (hb : lo ≤ b) (h : b^2 * |m| ≤ R) :
    |m| ≤ (lo^2)⁻¹ * R := by
  rw [← div_eq_inv_mul,le_div_iff₀ (by positivity : 0 < lo^2),mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl.le hb 2) (abs_nonneg _)).trans h

theorem scaled_critical (hs : Shape D t) (hL : P.L = Q.L)
    (h27 : Boosted P 27) (h81 : Boosted P 81) (h : FiniteExpansion D Q) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ ht : 0 < t ε,
      ∀ (A : D.Dynamics Q ε) (B : (bump D (t ε) ht).Dynamics P ε) (m : ℝ),
      A.Critical (D.center Q.L ε) m →
        B.Critical ((bump D (t ε) ht).center P.L ε) (m/(t ε)^2) := by
  obtain ⟨lo,hlo,_,ha⟩ := hs.amplitude
  obtain ⟨C,_,he⟩ := h
  obtain ⟨E,hE⟩ := uniform_expansion hs h27 h81
  let c := min (powerInt D 2) (powerInt D 4)
  let K := max M.K₁ (max C E)
  let F := (lo^2)⁻¹ * ((6*K+3)*(K/c)+Q.C)
  filter_upwards [he,hE,small_mass ((lo^2)⁻¹ * Q.C),small_mass ((P.L:ℝ)^2*|F|+P.C),
    Ioc_mem_nhdsGT (by norm_num : (0:ℝ)<1/5)] with ε h₀ h₁ h₂ h₃ hε ht A B m hm
  let g := D.center Q.L ε
  have hg : 0 < g := A.S.pos
  have hl := (ha ε hε).1.1
  let g' := (bump D (t ε) ht).center P.L ε
  have heq : g' = g/(t ε)^4 := by unfold g' g; rw [bump_center,hL]
  have ht' : MassBound B g' (m/(t ε)^2) F := by
    rw [heq]
    intro n hn
    have hh := paired_mass ht hL hs.nonzero (C := C) h₀ (h₁ ht) A B hg hm n hn
    unfold F; rw [mul_assoc]
    exact unscale_abs hlo hl hh
  have h₄ : |m/(t ε)^2| ≤ 1/4 * B.S.rg.b := by
    have hx := hm.2.2.1 0
    rw [Real.rpow_two] at hx
    apply le_trans _ h₂
    rw [mul_assoc]
    apply unscale_abs hlo hl
    rw [abs_div,abs_of_pos (by positivity : 0 < (t ε)^2),mul_div_cancel₀ _ (by positivity)]
    exact hx
  have hlam : B.S.rg.lam ≤ (P.L:ℝ)^2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le P.L1.le
      (show (3+ε)/2 ≤ 2 by linarith [B.small.half])
  have h₅ : (B.S.rg.lam * F + P.C) * ε^2 ≤ 1/4 * B.S.rg.b := by
    have hn : 0 ≤ B.S.rg.lam := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hb := (mul_le_mul_of_nonneg_left (le_abs_self F) hn).trans
      (mul_le_mul_of_nonneg_right hlam (abs_nonneg _))
    exact (mul_le_mul_of_nonneg_right (add_le_add_left hb _) (sq_nonneg _)).trans h₃
  have h₆ : |g'-g'| ≤ 1/32 * B.S.rg.a := by
    rw [sub_self,abs_zero]; exact mul_nonneg (by norm_num) B.S.rg.ap.le
  obtain ⟨m',hm'⟩ := B.tune g' h₆
  rw [hm'.2.2.2 _ (ht'.stays h₆ h₄ h₅)]
  exact hm'

theorem scaled_limit (hs : Shape D t) (hL : P.L = Q.L)
    (h27 : Boosted P 27) (h81 : Boosted P 81) (h : FiniteExpansion D Q) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ ht : 0 < t ε,
      ∀ (A : D.Dynamics Q ε) (B : (bump D (t ε) ht).Dynamics P ε) (ν : Law),
      OnCritical A ν →
        ∃ m, B.Critical ((bump D (t ε) ht).center P.L ε) m ∧
          (bump D (t ε) ht).IsLimit (scalingDimension ε)
            ((bump D (t ε) ht).center P.L ε) m P.L (amplify (t ε) ν) := by
  filter_upwards [scaled_critical hs hL h27 h81 h] with ε he ht A B ν hv
  obtain ⟨m,hm⟩ := A.tune (D.center Q.L ε) (by
    rw [sub_self,abs_zero]; exact mul_nonneg (by norm_num) A.S.rg.ap.le)
  refine ⟨_,he ht A B m hm,?_⟩
  rw [bump_center,hL]
  exact bump_limit ht Q.odd.pos (hv _ _ hm A.S.pos)

end
end ConformalPhi4.Flow.FC.UV
