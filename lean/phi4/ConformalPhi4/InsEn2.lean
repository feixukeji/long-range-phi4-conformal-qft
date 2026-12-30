/-
固定最粗的场，单位块上能量的期望。
-/
import ConformalPhi4.InsEn

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

open Classical in
section

variable {s : SD} (v : VB s) (b : Sm)

/-- 带插入的条件配分函数，插入与权之积有界。 -/
theorem ZO_val' {S : Strat (s.alg b).C} (hS : S.nxt = (s.alg b).nxt) (σ : (s.alg b).C → Yc) {𝒪 : Sm → ℝ} (hO : Measurable 𝒪) (h0 : ∀ φ, 0 ≤ 𝒪 φ) {Bo : ℝ} (hb0 : ∀ φ, |𝒪 φ * v.Gu φ| ≤ Bo) :
    (∫⋯∫⁻_(Ef S σ)ᶜ, (fun τ => ENNReal.ofReal (v.κc * (𝒪 (b + ∑ c, s.D.Ic s.L c.1 (τ c).1) * v.Gu (b + ∑ c, s.D.Ic s.L c.1 (τ c).1)))) ∂fun _ => γY) σ =
      ENNReal.ofReal (v.κc * v.B.ZO (Ωf S σ) v.V0 𝒪 s.J (b + ∑ c ∈ Ef S σ, s.D.Ic s.L c.1 (σ c).1)) := by
  obtain ⟨S', h1', _, h2⟩ := Zi_Zg v.B v.hN (Ωf S σ) v.V0 𝒪
  have hm0 : Measurable fun φ => 𝒪 φ * v.Gu φ := hO.mul v.Gu_meas
  have hm : Measurable fun φ => v.κc * (𝒪 φ * v.Gu φ) := hm0.const_mul _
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
    (fun φ => mul_nonneg v.κ0.le (mul_nonneg (h0 φ) (v.Gu_pos φ).le)) (M := v.κc * Bo) (fun φ => by
      rw [abs_mul, abs_of_pos v.κ0]
      exact mul_le_mul_of_nonneg_left (hb0 φ) v.κ0.le) b σ
  refine h3.trans (congrArg _ ?_)
  have h4 := Zg_add s.D (L := s.L) (S := S') hm0 hb0 hm0 hb0 v.κc 0 s.J (b + ∑ c ∈ Ef S σ, s.D.Ic s.L c.1 (σ c).1)
  simp only [zero_mul, add_zero] at h4
  rw [h2 s.J]
  exact h4

variable {b}

/-- 块上面的块不在 `Ω_1` 中时，未揭示的胞腔在该块上为零。 -/
lemma unrev_zero {S : Strat (s.alg b).C} (hS : S.nxt = (s.alg b).nxt) (σ : (s.alg b).C → Yc) {p : Pos} (hp : (up (L := s.L))^[1] ⟨0, p⟩ ∉ act (Ωf S σ) 1) {y : E3} (hy : y ∈ cb ⟨0, p⟩) {c : (s.alg b).C}
    (hc : c ∉ Ef S σ) (ξ : Xc) : (s.D.Ic s.L c.1 ξ : E3 → ℝ) y = 0 := by
  by_contra h
  have hyB : y ∈ Bc s.L c.1 := by
    by_contra h'; exact h (s.D.Ic_supp s.odd.pos c.1 ξ h')
  refine hc (stop_all hS ?_)
  have hlev : Levels s.L (Ωf S σ) := lev_Ω (Ef S σ) σ
  set l := c.1.lev with hl
  obtain ⟨h1, h2⟩ := iter_up hlev ⟨0, p⟩ l
  set Q := (up (L := s.L))^[l] ⟨0, p⟩ with hQ
  have hQl : Q.lev = l := by rw [h1]; simp
  have hL0 : (0 : ℝ) < (s.L : ℝ) ^ l := pow_pos s.L0 _
  refine ⟨Q.pos, fun k => ?_, fun h3 => hp ?_⟩
  · have a1 := (Set.mem_Icc.1 (hyB k (mem_univ _)))
    have a2 := hy k
    have a3 : 2 * |(p k : ℝ) - (s.L : ℝ) ^ l * Q.pos k| ≤ (s.L : ℝ) ^ l - 1 := by
      have h4 := h2 k
      have e1 : ctr s.L (⟨0, p⟩ : Blk) k = p k := by simp [ctr]
      have e2 : side s.L (⟨0, p⟩ : Blk) = 1 := by simp [side]
      rw [e1, e2, ctr, side, hQl] at h4
      exact_mod_cast h4
    have e3 : ((ctr s.L c.1 k : ℤ) : ℝ) = (s.L : ℝ) ^ l * c.1.pos k := by simp [ctr, hl]
    rw [e3] at a1
    have a4 := ((SD.ok (K0 s) b).Sq_r c.1)
    have a4' : Rc s.L l + (s.L : ℝ) ^ l ≤ ((s.alg b).r + 1 / 2) * (s.L : ℝ) ^ l := a4
    obtain ⟨a5, a6⟩ := abs_le.1 (show |(p k : ℝ) - (s.L : ℝ) ^ l * Q.pos k| ≤ ((s.L : ℝ) ^ l - 1) / 2 by linarith)
    have a7 : |(s.L : ℝ) ^ l * ((Q.pos k : ℝ) - c.1.pos k)| ≤ (s.L : ℝ) ^ l * ((s.alg b).r + 1) := by
      rw [abs_le]; constructor <;> nlinarith [a1.1, a1.2, a2.1, a2.2]
    rw [abs_mul, abs_of_pos hL0] at a7
    have a8 := le_of_mul_le_mul_left a7 hL0
    exact_mod_cast a8
  · refine act_anti hlev p (show 1 ≤ l + 1 by omega) ?_
    refine mem_act.2 ⟨by rw [Function.iterate_succ_apply', ← hQ]; simp [up, hQl], ?_⟩
    rw [Function.iterate_succ_apply', ← hQ]
    exact h3

/-- 坏的情形：块是第 0 层的终块，其能量就是终块的能量。 -/
lemma bad_e4 {p : Pos} (hpM : ∀ k, |p k| ≤ s.M) (σ : (s.alg b).C → Yc) {ρ : ℕ} (hp : (up (L := s.L))^[1] ⟨0, p⟩ ∉ act (Ωf (St b (K0 s)) σ) 1) :
    e4 p (Tot b σ) ≤ ee b (K0 s) (InR s.L p ρ) σ := by
  have hS : (St b (K0 s)).nxt = (s.alg b).nxt := rfl
  have h1 : (⟨0, p⟩ : Blk) ∈ (fin' (St b (K0 s)) σ).filter (InR s.L p ρ) := by
    refine Finset.mem_filter.2 ⟨mem_fin'.2 ⟨Nat.zero_le _, ?_, fun h => hp ?_⟩, fun k => ?_⟩
    · show p ∈ Ωf (St b (K0 s)) σ 0
      exact Fintype.mem_piFinset.2 fun k => Finset.mem_Icc.2 (abs_le.1 (hpM k))
    · exact mem_act.2 ⟨rfl, h⟩
    · have e1 : ctr s.L (⟨0, p⟩ : Blk) k = p k := by simp [ctr]
      rw [e1, sub_self, abs_zero]; positivity
  have h2 : e4 p (Tot b σ) = en s.D.Δ s.L (Ph b (K0 s) σ) ⟨0, p⟩ := by
    have e1 : Qh s.L (⟨0, p⟩ : Blk) = cb ⟨0, p⟩ := by
      ext y; simp [Qh, cb]
    rw [en, e1]
    simp only [pow_zero, Real.one_rpow, one_mul]
    refine setIntegral_congr_fun (cb_meas _) fun y hy => ?_
    have h3 : (Tot b σ : E3 → ℝ) y = (Ph b (K0 s) σ : E3 → ℝ) y := by
      have e : Tot b σ = Ph b (K0 s) σ + ∑ c ∈ (Ef (St b (K0 s)) σ)ᶜ, s.D.Ic s.L c.1 (σ c).1 := by
        show b + ∑ c, s.D.Ic s.L c.1 (σ c).1 = (b + ∑ c ∈ Ef (St b (K0 s)) σ, s.D.Ic s.L c.1 (σ c).1) + _
        rw [← Finset.sum_add_sum_compl (Ef (St b (K0 s)) σ), add_assoc]
      rw [e]
      show (Ph b (K0 s) σ : E3 → ℝ) y + (∑ c ∈ (Ef (St b (K0 s)) σ)ᶜ, s.D.Ic s.L c.1 (σ c).1 : Sm).1 y = _
      rw [sm_sum_apply, Finset.sum_eq_zero, add_zero]
      intro c hc
      exact unrev_zero hS σ hp hy (Finset.mem_compl.1 hc) _
    show (Tot b σ : E3 → ℝ) y ^ 4 = (Ph b (K0 s) σ : E3 → ℝ) y ^ 4
    rw [h3]
  rw [h2]
  exact Finset.single_le_sum (f := fun Q => en s.D.Δ s.L (Ph b (K0 s) σ) Q) (fun _ _ => en_nonneg _ _) h1

end

end FC

end Flow

end ConformalPhi4
