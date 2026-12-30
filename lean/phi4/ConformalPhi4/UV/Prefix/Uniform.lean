import ConformalPhi4.UV.Prefix.Budget
import ConformalPhi4.UV.Noise

/-! 一阶响应在 ε 依赖的归一化下也有共同余项常数。
只对振幅所在的紧区间取最大值。 -/
open Finset MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV
open DCutoff Tiling BMS Volume Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
    {t : ℝ → ℝ} {b : ℝ}

lemma powerInt_bump (D : DCutoff) (hb : 0 < b) (j : ℕ) :
    powerInt (bump D b hb) j = b^j * powerInt D j := by
  simp only [powerInt,bump,mul_pow,integral_const_mul]

lemma error_bounded (D : DCutoff) (P : Plan N) {lo hi : ℝ} (u : ℝ) :
    ∃ B : ℝ, ∀ b ∈ Set.Icc lo hi, ∀ hb : 0 < b, |errorPrice (bump D b hb) P u| ≤ B := by
  let f (b : ℝ) := (|u|^4 * |b^4 * powerInt D 4| + |u|^2 * |b^2 * powerInt D 2|) * P.coeff
  let d (b : ℝ) := max 1 (‖u*b‖ * C2 0 D.bump)
  let a := ∑ j ∈ (mi 6).filter (fun j => j ≠ 0), qI (block 0 0) (pa j) D.bump
  let c (b : ℝ) := Real.exp (P.κ * ((u*b)^2*a))
  let F (b : ℝ) := |Real.exp |f b| * rootPrice P (d b) (c b) + rootPrice P 1 1|
  have hf : Continuous f := by unfold f; fun_prop
  have hd : Continuous d := by unfold d; fun_prop
  have hc : Continuous c := by unfold c; fun_prop
  have hF : Continuous F := by unfold F rootPrice jetFactor; fun_prop
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := lo) (b := hi)).bddAbove_image hF.continuousOn
  refine ⟨B,fun b h hb => ?_⟩
  have h₁ : changePrice (bump D b hb) P u = f b := by
    simp only [changePrice,powerInt_bump,f]
  have hw : (bump D b hb).bump = b • D.bump := rfl
  have h₂ : probeSize (bump D b hb) u = d b := by
    rw [probeSize,hw,smul_smul,map_smul_eq_mul]
  have h₃ : probeReg (bump D b hb) u P.κ = c b := by
    rw [probeReg,hw,smul_smul,largeReg_restrictSmooth,central,prod_singleton]
    simp_rw [qI_smul,← mul_sum]
    rfl
  rw [errorPrice,h₁,h₂,h₃]
  exact hB (Set.mem_image_of_mem F h)

def AtDepth (D : DCutoff) (P : Plan N) (ε C : ℝ) :=
  ∀ A : D.Dynamics P ε, ∀ g m : ℝ, 0 < g → ∀ n : ℕ, Through A g m n →
    ∀ᶠ q : ℕ in atTop, ∀ γ, D.Gaussian (scalingDimension ε) P.L n q γ →
      ∀ u : ℝ, u = 1 ∨ u = 2 → |response D (scalingDimension ε) g m P.L n q γ u -
        changeAt A g m n u| ≤ C * ε^2

theorem uniform_expansion (hs : Shape D t) (h27 : Boosted P 27) (h81 : Boosted P 81) :
    ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ ht : 0 < t ε, AtDepth (bump D (t ε) ht) P ε C := by
  let : NeZero P.L := ⟨P.odd.pos.ne'⟩
  obtain ⟨lo,_,hi,ha⟩ := hs.amplitude
  obtain ⟨B,hB⟩ := error_bounded D P (lo := lo) (hi := hi) 1
  obtain ⟨E,hE⟩ := error_bounded D P (lo := lo) (hi := hi) 2
  let C := max B E
  have ht : ∀ᶠ e in 𝓝[>] (0:ℝ), P.A*e ≤ P.cL := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (div_pos P.clp P.Ap))] with e he
    rw [mul_comm]; exact (le_div_iff₀ P.Ap).mp (le_of_lt he)
  have hu : ∀ᶠ e in 𝓝[>] (0:ℝ), C * e^2 ≤ 1/2 := by
    have hv : Continuous fun e : ℝ => C*e^2 := by fun_prop
    exact mem_nhdsWithin_of_mem_nhds (hv.continuousAt.preimage_mem_nhds
      (ge_mem_nhds (by norm_num : C * (0:ℝ)^2 < 1/2)))
  refine ⟨2*C,?_⟩
  filter_upwards [markRoom_uniform h27 h81,terminal_uniform h27,ht,hu,
    Ioc_mem_nhdsGT (by norm_num : (0:ℝ)<1/5)] with ε hm hv he hu hε hp A g m hg n hc
  let D' := bump D (t ε) hp
  have hε' := (ha ε hε).1
  have hf := front_bulk_through (hm D' A) he hc
  filter_upwards [eventually_ge_atTop 29,(tendsto_add_atTop_nat 3).eventually (probe_reg D' 1 P.κp.le),
    (tendsto_add_atTop_nat 3).eventually (probe_reg D' 2 P.κp.le)] with q hq h₁ h₂ γ law u hw
  rcases hw with rfl | rfl
  · exact response_error (hv D' A) hf hg hc (by omega) law 1 h₁
      ((le_abs_self _).trans ((hB _ hε' hp).trans (le_max_left ..))) hu
  exact response_error (hv D' A) hf hg hc (by omega) law 2 h₂
    ((le_abs_self _).trans ((hE _ hε' hp).trans (le_max_right ..))) hu

end
end ConformalPhi4.Flow.FC.UV
