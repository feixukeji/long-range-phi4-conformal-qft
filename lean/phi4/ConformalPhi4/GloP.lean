/-
取 `D` 为胞腔 `c` 中心处的单位块，则 `c` 必被揭示；于是 `E_Q[ω_c²]` 由能量控制。
-/
import ConformalPhi4.GloO

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

open Classical in
section

variable {s : SD} {v : VB s} {b : Sm} {W : ((s.alg b).C → Yc) → ℝ≥0∞}

/-- 胞腔的中心，作为单位块的位置。 -/
def cpos (s : SD) (c : Blk) : Pos := fun k => ctr s.L c k

/-- **`c` 必被揭示。** -/
lemma rev_c {c : Blk} (hD : cpos s c ∈ s.Ds) (c' : (s.alg b).C) (hc : c'.1 = c) (K : SD.Cut s) (σ : (s.alg b).C → Yc) : c' ∈ Ef (St b K) σ := by
  subst hc
  refine stop_all (S := St b K) rfl ⟨c'.1.pos, fun k => by rw [sub_self, abs_zero]; positivity, fun h => ?_⟩
  refine not_bad s.odd.pos (Nat.succ_pos _) h (Or.inl (Or.inr (Or.inl ⟨Nat.succ_pos _, _, hD, fun k => ?_⟩)))
  have h2 := sub_up s.odd c'.1 k
  have h3 : ctr s.L ⟨0, cpos s c'.1⟩ k = ctr s.L c'.1 k := by simp [ctr, cpos]
  show 2 * |ctr s.L ⟨0, cpos s c'.1⟩ k - ctr s.L (up (L := s.L) c'.1) k| ≤ side s.L ⟨0, cpos s c'.1⟩ + side s.L (up (L := s.L) c'.1)
  have h4 : side s.L ⟨0, cpos s c'.1⟩ = 1 := by simp [side]
  have h5 := side_pos s.odd.pos c'.1
  rw [h3, h4]; linarith

/-- 常数。 -/
noncomputable def Cω (s : SD) : ℝ := s.ϱ ^ 2 + 2 / lam s * (1 + qϱ s * ((s.L : ℝ) ^ 6 + nJ s (r1 s)))

lemma Cω_nonneg : 0 ≤ Cω s := by
  have := lam_pos (s := s); have := qϱ_pos (s := s); have := nJ_nonneg (s := s) (r1 s); have := s.L0
  unfold Cω; positivity

/-- 固定最粗的场时 `ω_c²` 的界。 -/
lemma om2_fix (hW : Wt W) {c : Blk} (hD : cpos s c ∈ s.Ds) (c' : (s.alg b).C) (hc : c'.1 = c) :
    Integrable (fun σ => s.D.om s.L (s.N + 2) c (σ c').1 ^ 2) (νW b W) ∧ ∫ σ, s.D.om s.L (s.N + 2) c (σ c').1 ^ 2 ∂(νW b W) ≤ Cω s * (Vq v b W (cpos s c) (r1 s) + Z0 b W) := by
  have hν := νW_fin b hW
  have hl := lam_pos (s := s); have hq := qϱ_pos (s := s); have hZ := (Z0_pos b hW).le
  have hr := r1_ge (s := s)
  have hn := nJ_nonneg (s := s) (r1 s)
  have hi : Integrable (fun σ => s.D.om s.L (s.N + 2) c (σ c').1 ^ 2) (νW b W) := by
    have h1 : Integrable (fun y : Yc => s.D.om s.L (s.N + 2) c y.1 ^ 2) γY := (om_pow_int s.D (L3 s) (s.N + 2) c 2).comp_fst (stdγ ℕ)
    exact (integrable_comp_eval (μ := fun _ : (s.alg b).C => γY) (i := c') h1).mono_measure (νW_le b hW)
  refine ⟨hi, ?_⟩
  have m1 := m1_bd (b := b) (K := K0 s) hW (InR s.L (cpos s c) (s.L ^ s.J))
  have m2 := nn_E (b := b) hW (z := cpos s c) hr
  have m3 : ∫ σ, hh b (K0 s) W (InR s.L (cpos s c) (s.L ^ s.J)) σ ∂(νW b W) ≤ aE b W (cpos s c) (r1 s) := aE_mono hW (by omega)
  have h1 : ∫ σ, s.D.om s.L (s.N + 2) c (σ c').1 ^ 2 ∂(νW b W) ≤ ∫ σ, (s.ϱ ^ 2 + sE b (K0 s) (InR s.L (cpos s c) (s.L ^ s.J)) (m1f b) σ) ∂(νW b W) := by
    refine integral_mono hi ((integrable_const _).add (sE_ν hW _ m1f_int)) fun σ => ?_
    have h2 : m1f b c' (σ c') ≤ sE b (K0 s) (InR s.L (cpos s c) (s.L ^ s.J)) (m1f b) σ :=
      Finset.single_le_sum (f := fun d => m1f b d (σ d)) (fun d _ => m1f_nonneg d _) (Finset.mem_filter.2 ⟨rev_c hD c' hc (K0 s) σ, fun k => by
        rw [hc]; show |ctr s.L c k - ctr s.L c k| ≤ _; rw [sub_self, abs_zero]; positivity⟩)
    have h3 : s.D.om s.L (s.N + 2) c (σ c').1 ^ 2 ≤ s.ϱ ^ 2 + m1f b c' (σ c') := by
      unfold m1f
      rw [hc]
      split_ifs with h4
      · nlinarith [sq_nonneg s.ϱ]
      · rw [add_zero]
        exact pow_le_pow_left₀ (s.D.om_nonneg _ _ _) (not_lt.1 h4) 2
    show _ ≤ s.ϱ ^ 2 + sE b (K0 s) (InR s.L (cpos s c) (s.L ^ s.J)) (m1f b) σ
    linarith
  rw [integral_add (integrable_const _) (sE_ν hW _ m1f_int), const_ν] at h1
  set M := ∫ σ, sE b (K0 s) (InR s.L (cpos s c) (s.L ^ s.J)) (m1f b) σ ∂(νW b W)
  set a := aE b W (cpos s c) (r1 s); set x := xE b W (cpos s c) (r1 s); set Z := Z0 b W; set n := nJ s (r1 s)
  have ha : 0 ≤ a := aE_nonneg
  have hx : 0 ≤ x := xE_nonneg
  have he : 0 ≤ v.g₀ / 2 * eE b W (cpos s c) (r1 s) := mul_nonneg (by have := v.g0; positivity) eE_nonneg
  have hV : Vq v b W (cpos s c) (r1 s) = a + v.g₀ / 2 * eE b W (cpos s c) (r1 s) + x := Vq_eq v
  have hL := s.L0
  have h4 : lam s / 2 * M ≤ a + qϱ s * ((s.L : ℝ) ^ 6 * x + n * Z) := m1.trans (add_le_add m3 (mul_le_mul_of_nonneg_left m2 hq.le))
  have h5 : M ≤ 2 / lam s * (a + qϱ s * ((s.L : ℝ) ^ 6 * x + n * Z)) := by
    calc M = 2 / lam s * (lam s / 2 * M) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
  have h6 : a + qϱ s * ((s.L : ℝ) ^ 6 * x + n * Z) ≤ (1 + qϱ s * ((s.L : ℝ) ^ 6 + n)) * (Vq v b W (cpos s c) (r1 s) + Z) := by
    rw [hV]
    set e := v.g₀ / 2 * eE b W (cpos s c) (r1 s)
    have p1 : 0 ≤ qϱ s * (s.L : ℝ) ^ 6 * (a + e + Z) := by positivity
    have p2 : 0 ≤ qϱ s * n * (a + e + x) := by positivity
    linarith
  have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 2 / lam s)
  have h8 : s.ϱ ^ 2 * Z ≤ s.ϱ ^ 2 * (Vq v b W (cpos s c) (r1 s) + Z) := mul_le_mul_of_nonneg_left (by rw [hV]; linarith) (sq_nonneg _)
  unfold Cω
  linarith

end

end FC

end Flow

end ConformalPhi4
