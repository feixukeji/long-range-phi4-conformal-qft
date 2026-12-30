/-
定理 F 的准备：带插入的条件配分函数，坏块数的下界。
-/
import ConformalPhi4.EnS
import ConformalPhi4.ThFA
import ConformalPhi4.Tower
import ConformalPhi4.NearE

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

open Classical in
section

variable {s : SD} {b : Sm}

/-- **停止水平低时坏块多。** -/
lemma xR_low (K : SD.Cut s) (σ : (s.alg b).C → Yc) (p : Pos) {k ρ : ℕ} (hk : 1 ≤ k) (hρ : s.L ^ s.J ≤ ρ) (h : (up (L := s.L))^[k] ⟨0, p⟩ ∉ act (Ωf (St b K) σ) k) :
    (s.J : ℝ) - k ≤ (xR (St b K) σ p ρ : ℝ) := by
  have hlev := lev_Ω (Ef (St b K) σ) σ
  have h1 : ∀ j ∈ Finset.Icc k s.J, 1 ≤ (XB (St b K) σ p ρ j).card := fun j hj => by
    obtain ⟨h2, h3⟩ := Finset.mem_Icc.1 hj
    obtain ⟨h4, h5⟩ := iter_up hlev ⟨0, p⟩ j
    refine Finset.card_pos.2 ⟨((up (L := s.L))^[j] ⟨0, p⟩).pos, Finset.mem_filter.2 ⟨(mem_bxP s.odd.pos).2 fun i => ?_, fun h6 => h ?_⟩⟩
    · have h7 := h5 i
      have e1 : ctr s.L (⟨0, p⟩ : Blk) i = p i := by simp [ctr]
      have e2 : (up (L := s.L))^[j] ⟨0, p⟩ = ⟨j, ((up (L := s.L))^[j] ⟨0, p⟩).pos⟩ := Blk.ext (h4.trans (by simp)) rfl
      have e4 : side s.L (⟨0, p⟩ : Blk) = 1 := by simp [side]
      change 2 * |ctr s.L (⟨0, p⟩ : Blk) i - ctr s.L ((up (L := s.L))^[j] ⟨0, p⟩) i| ≤ side s.L ((up (L := s.L))^[j] ⟨0, p⟩) - side s.L (⟨0, p⟩ : Blk) at h7
      rw [e2, e1, e4] at h7
      have e3 : side s.L (⟨j, ((up (L := s.L))^[j] ⟨0, p⟩).pos⟩ : Blk) = (s.L : ℤ) ^ j := rfl
      rw [e3, abs_sub_comm] at h7
      have h8 : (s.L : ℤ) ^ j ≤ (s.L : ℤ) ^ s.J := pow_le_pow_right₀ (by have := s.large; omega) h3
      have h9 : ((s.L ^ s.J : ℕ) : ℤ) ≤ ρ := by exact_mod_cast hρ
      push_cast at h9
      have := abs_nonneg (ctr s.L (⟨j, ((up (L := s.L))^[j] ⟨0, p⟩).pos⟩ : Blk) i - p i)
      show |ctr s.L (⟨j, _⟩ : Blk) i - p i| ≤ _
      linarith
    · refine act_anti hlev p h2 (mem_act.2 ⟨h4.trans (by simp), ?_⟩)
      exact h6
  have h2 : s.J - k ≤ xR (St b K) σ p ρ := by
    have h3 : ∑ j ∈ Finset.Icc k s.J, 1 ≤ ∑ j ∈ Finset.Icc 1 s.J, (XB (St b K) σ p ρ j).card :=
      (Finset.sum_le_sum h1).trans (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc hk le_rfl))
    rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one] at h3
    show _ ≤ ∑ j ∈ Finset.Icc 1 s.J, (XB (St b K) σ p ρ j).card
    omega
  have h3 : (s.J : ℝ) ≤ (xR (St b K) σ p ρ : ℝ) + k := by exact_mod_cast (by omega : s.J ≤ xR (St b K) σ p ρ + k)
  linarith

variable (v : VB s) (b)

/-- **带插入的条件配分函数。** -/
theorem ZO_val {S : Strat (s.alg b).C} (hS : S.nxt = (s.alg b).nxt) (σ : (s.alg b).C → Yc) {𝒪 : Sm → ℝ} (hO : Measurable 𝒪) (h0 : ∀ φ, 0 ≤ 𝒪 φ) (h1 : ∀ φ, 𝒪 φ ≤ 1) :
    (∫⋯∫⁻_(Ef S σ)ᶜ, (fun τ => ENNReal.ofReal (v.κc * (𝒪 (b + ∑ c, s.D.Ic s.L c.1 (τ c).1) * v.Gu (b + ∑ c, s.D.Ic s.L c.1 (τ c).1)))) ∂fun _ => γY) σ =
      ENNReal.ofReal (v.κc * v.B.ZO (Ωf S σ) v.V0 𝒪 s.J (b + ∑ c ∈ Ef S σ, s.D.Ic s.L c.1 (σ c).1)) := by
  obtain ⟨S', h1', _, h2⟩ := Zi_Zg v.B v.hN (Ωf S σ) v.V0 𝒪
  have hm0 : Measurable fun φ => 𝒪 φ * v.Gu φ := hO.mul v.Gu_meas
  have hm : Measurable fun φ => v.κc * (𝒪 φ * v.Gu φ) := hm0.const_mul _
  have hb0 : ∀ φ, |𝒪 φ * v.Gu φ| ≤ v.κc⁻¹ := fun φ => by
    rw [abs_mul, abs_of_nonneg (h0 φ)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (h1 φ)).trans (v.Gu_bd φ)
  have h3 := lm_Zg (D := s.D) (s.alg b) rfl (lev_Ω (Ef S σ) σ) (E := Ef S σ) (fun c => ⟨fun h => fin_ex hS h, fun h => stop_all hS h⟩)
    (fun j hj => by
      by_contra h
      obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 h
      have := Om_le s.odd.pos (by omega) ha
      omega)
    (fun i a hi h => by
      have h4 : par s.L a ∈ Ωf S σ (i + 1) := by
        by_contra h5
        exact h ⟨a, fun k => by rw [sub_self, abs_zero]; positivity, h5⟩
      refine s.mem_Cl.2 ⟨hi.le, fun k => ?_⟩
      have h5 := VB.child_Q b h4 k
      have h6 := s.hM; have h7 := s.hMc
      have := abs_nonneg (a k)
      show |a k| ≤ _
      omega) (S := S') h1' (G := fun φ => v.κc * (𝒪 φ * v.Gu φ)) hm
    (fun φ => mul_nonneg v.κ0.le (mul_nonneg (h0 φ) (v.Gu_pos φ).le)) (M := 1) (fun φ => by
      rw [abs_mul, abs_of_pos v.κ0]
      calc _ ≤ v.κc * v.κc⁻¹ := mul_le_mul_of_nonneg_left (hb0 φ) v.κ0.le
        _ = 1 := mul_inv_cancel₀ v.κ0.ne') b σ
  refine h3.trans (congrArg _ ?_)
  have h4 := Zg_add s.D (L := s.L) (S := S') hm0 hb0 hm0 hb0 v.κc 0 s.J (b + ∑ c ∈ Ef S σ, s.D.Ic s.L c.1 (σ c).1)
  simp only [zero_mul, add_zero] at h4
  rw [h2 s.J]
  exact h4

end

end FC

end Flow

end ConformalPhi4
