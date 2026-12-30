import ConformalPhi4.UV.Mass

/-! §8 跨块长比较的数值部分，及有公共幂时的测度识别。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV
open DCutoff BMS
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
variable {ρ σ : Mollifier R3} {N : NoiseBasis ρ} {N' : NoiseBasis σ}
  {P : Plan N} {Q : Plan N'} {D : DCutoff} {C c : ℝ}

/-- 壳端点比较只在另一个块长的调谐质量以及一个共同的 g 上使用。
估计中的系数可以依赖这两个块长。 -/
def Expansion (D : DCutoff) (P : Plan N) (Q : Plan N') :=
  ∃ C ≥ (0:ℝ), ∃ c > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
    ∀ (A : D.Dynamics P ε) (A' : D.Dynamics Q ε) m,
      A'.Critical (D.center P.L ε) m → PairTests A A' (D.center P.L ε) m C c

/-- 可直接用于 Limit.CommonData 里的测度。 -/
def OnCritical {ε : ℝ} (A : D.Dynamics P ε) (ν : Law) :=
  ∀ g m, A.Critical g m → 0 < g → D.IsLimit (scalingDimension ε) g m P.L ν

theorem common_of_massBound (hd : ∃ x, D.g x ≠ 0) (M : ℝ)
    (h : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (A : D.Dynamics P ε) (A' : D.Dynamics Q ε) m,
      A'.Critical (D.center P.L ε) m → MassBound A (D.center P.L ε) m M) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (A : D.Dynamics P ε) (A' : D.Dynamics Q ε),
      0 < D.center P.L ε ∧
      ∃ m, A.Critical (D.center P.L ε) m ∧ A'.Critical (D.center P.L ε) m := by
  let K := (P.L:ℝ)^2 * |M| + P.C
  have aux (u : ℝ) : ∀ᶠ e in 𝓝[>] (0:ℝ), u * e^2 ≤ 1/4 * e^(2-1/64:ℝ) := by
    simpa only [Real.rpow_two] using eventually_power_le u (p := 2) (q := 2-1/64)
      (show (0:ℝ) < 1/4 by norm_num) (by norm_num)
  filter_upwards [common_quartic hd P.L1 Q.L1,h,aux Q.C,aux K]
    with ε hε ht hQ hK
  intro A A'
  let g := D.center P.L ε
  have hg : |g - D.center P.L ε| ≤ 1/32 * A.S.rg.a := by
    unfold g; rw [sub_self,abs_zero]
    exact mul_nonneg (by norm_num) A.S.rg.ap.le
  obtain ⟨m,hm⟩ := A.tune g hg
  obtain ⟨m',hm'⟩ := A'.tune g hε.2
  have hm₀ : |m'| ≤ 1/4 * A.S.rg.b := by
    have h₀ := hm'.2.2.1 0
    rw [Real.rpow_two] at h₀
    exact h₀.trans hQ
  have hlam : A.S.rg.lam ≤ (P.L:ℝ)^2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le P.L1.le
      (show (3+ε)/2 ≤ 2 by linarith [A.small.half])
  have hm₁ : (A.S.rg.lam * M + P.C) * ε^2 ≤ 1/4 * A.S.rg.b := by
    have hl : 0 ≤ A.S.rg.lam := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hu := (mul_le_mul_of_nonneg_left (le_abs_self M) hl).trans
      (mul_le_mul_of_nonneg_right hlam (abs_nonneg _))
    exact (mul_le_mul_of_nonneg_right (add_le_add_left hu _) (sq_nonneg _)).trans hK
  have hm₂ := (ht A A' m' hm').stays hg hm₀ hm₁
  obtain rfl := hm.2.2.2 m' hm₂
  exact ⟨hε.1,m',hm,hm'⟩

theorem Expansion.common (hd : ∃ x, D.g x ≠ 0) (ht : Expansion D P Q) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (A : D.Dynamics P ε) (A' : D.Dynamics Q ε),
      0 < D.center P.L ε ∧
      ∃ m, A.Critical (D.center P.L ε) m ∧ A'.Critical (D.center P.L ε) m := by
  obtain ⟨C,hC,c,hc,h⟩ := ht
  apply common_of_massBound hd (matchCost Q C c)
  filter_upwards [h] with ε he A A' m hm
  exact (he A A' m hm).mass hc hC hm

theorem Expansion.equal_of_common_power (hd : ∃ x, D.g x ≠ 0) (ht : Expansion D P Q)
    {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (he : P.L^k = Q.L^l) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (A : D.Dynamics P ε) (A' : D.Dynamics Q ε),
      ∀ μ ν, OnCritical A μ → OnCritical A' ν → μ = ν := by
  filter_upwards [ht.common hd] with ε h
  intro A A' μ ν hμ hν
  obtain ⟨hg,m,ha,hb⟩ := h A A'
  exact (hμ _ m ha hg).of_common_power (hν _ m hb hg) hk hl he

end
end ConformalPhi4.Flow.FC.UV
