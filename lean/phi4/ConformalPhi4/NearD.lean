/-
引理 15.12，近处：`∫ g φ` 的二阶矩由 `V` 控制（对固定的最粗的场）。
-/
import ConformalPhi4.NearC

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

open Classical in
section

variable {s : SD} {v : VB s} {b : Sm} {g : Sm} {x₀ : E3} {d Cg : ℝ} {W : ((s.alg b).C → Yc) → ℝ≥0∞}

/-- 附近的终块的加权能量与个数。 -/
noncomputable def Eσ (b : Sm) (x₀ : E3) (d : ℝ) (σ : (s.alg b).C → Yc) : ℝ :=
  ∑ Q ∈ (fin' (St b (K0 s)) σ).filter (nr s x₀ d), vp (tJ s) x₀ (ct s.L Q) * (1 + en s.D.Δ s.L (Ph b (K0 s) σ) Q)

lemma Eσ_nonneg (σ : (s.alg b).C → Yc) : 0 ≤ Eσ b x₀ d σ := Finset.sum_nonneg fun Q _ => mul_nonneg (vp_pos tJ_pos _ _).le (by have := en_nonneg (Δ := s.D.Δ) (L := s.L) (Ph b (K0 s) σ) Q; linarith)

/-- 附近的格点。 -/
noncomputable def An (s : SD) (x₀ : E3) (d : ℝ) : Finset Pos := (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(s.Mc : ℤ)) s.Mc).filter fun a => ‖(ct s.L ⟨s.J, a⟩ : E3) - x₀‖ ≤ d + 3 * tJ s

/-- 格点处的中心。 -/
def zJ (s : SD) (a : Pos) : Pos := fun k => ctr s.L ⟨s.J, a⟩ k

/-- 格点的权之和有界。 -/
lemma sum_An : ∑ a ∈ An s x₀ d, vp (tJ s) x₀ (ct s.L ⟨s.J, a⟩) ≤ 6 * I4 := by
  have ht := tJ_pos (s := s)
  have hv := vp_int ht x₀
  have h1 : ∀ a ∈ An s x₀ d, vp (tJ s) x₀ (ct s.L ⟨s.J, a⟩) ≤ 6 * (tJ s ^ 3)⁻¹ * ∫ x in Qh s.L ⟨s.J, a⟩, vp (tJ s) x₀ x := fun a _ => by
    have h2 : ∀ x ∈ Qh s.L ⟨s.J, a⟩, vp (tJ s) x₀ (ct s.L ⟨s.J, a⟩) / 6 ≤ vp (tJ s) x₀ x := fun x hx => by
      have h3 := vp_near ht (x₀ := x₀) (y := (ct s.L ⟨s.J, a⟩ : E3)) (y' := x) (a := 1 / 2) (by norm_num) (by
        rw [norm_sub_rev]; exact (ct_dist (Qh_Cq _ hx)).trans (le_of_eq (by show (s.L : ℝ) ^ s.J / 2 = _; unfold tJ; ring)))
      have h4 := (vp_pos ht x₀ x).le
      have : (1 + 1 / 2 : ℝ) ^ 4 ≤ 6 := by norm_num
      rw [div_le_iff₀ (by norm_num)]
      nlinarith
    have hvol : volume.real (Qh s.L ⟨s.J, a⟩) = tJ s ^ 3 := by
      rw [Measure.real, CD.Qh_vol s.odd.pos, ENNReal.toReal_ofReal (by have := s.L0; positivity)]; rfl
    have h5 : vp (tJ s) x₀ (ct s.L ⟨s.J, a⟩) / 6 * tJ s ^ 3 ≤ ∫ x in Qh s.L ⟨s.J, a⟩, vp (tJ s) x₀ x := by
      rw [← hvol, mul_comm, ← smul_eq_mul, ← setIntegral_const]
      exact setIntegral_mono_on (integrableOn_const (by rw [CD.Qh_vol s.odd.pos]; exact ENNReal.ofReal_ne_top)) hv.integrableOn (Qh_meas _) h2
    calc _ = 6 * (tJ s ^ 3)⁻¹ * (vp (tJ s) x₀ (ct s.L ⟨s.J, a⟩) / 6 * tJ s ^ 3) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)
  refine (Finset.sum_le_sum h1).trans ?_
  have hd : ((An s x₀ d : Set Pos)).PairwiseDisjoint fun a => Qh s.L ⟨s.J, a⟩ := fun a _ a' _ hne => Set.disjoint_left.2 fun x h h' => hne (by
    have e := cof_uniq s.odd.pos h; have e' := cof_uniq s.odd.pos h'
    exact congrArg Blk.pos (e.trans e'.symm))
  rw [← Finset.mul_sum, ← integral_biUnion_finset _ (fun a _ => Qh_meas _) hd fun a _ => hv.integrableOn]
  have h6 : ∫ x in ⋃ a ∈ An s x₀ d, Qh s.L ⟨s.J, a⟩, vp (tJ s) x₀ x ≤ tJ s ^ 3 * I4 := by
    rw [← vp_val ht x₀]; exact setIntegral_le_integral hv (ae_of_all _ fun x => (vp_pos ht x₀ x).le)
  calc _ ≤ 6 * (tJ s ^ 3)⁻¹ * (tJ s ^ 3 * I4) := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = _ := by field_simp

/-- 按格点分组。 -/
lemma Eσ_le (σ : (s.alg b).C → Yc) : Eσ b x₀ d σ ≤ 6 * ∑ a ∈ An s x₀ d, vp (tJ s) x₀ (ct s.L ⟨s.J, a⟩) * (tt b (K0 s) (InR s.L (zJ s a) (s.L ^ s.J)) σ + ee b (K0 s) (InR s.L (zJ s a) (s.L ^ s.J)) σ) := by
  have ht := tJ_pos (s := s)
  set F := (fin' (St b (K0 s)) σ).filter (nr s x₀ d) with hF
  set e : Blk → ℝ := fun Q => 1 + en s.D.Δ s.L (Ph b (K0 s) σ) Q with he
  have he0 : ∀ Q, 0 ≤ e Q := fun Q => by have := en_nonneg (Δ := s.D.Δ) (L := s.L) (Ph b (K0 s) σ) Q; rw [he]; dsimp only; linarith
  set q : Blk → Pos := fun Q => (cof s.L s.J (ct s.L Q)).pos with hq
  have h0 : ∀ Q ∈ F, ‖(ct s.L Q : E3) - (ct s.L ⟨s.J, q Q⟩ : E3)‖ ≤ tJ s / 2 := fun Q _ => ct_dist (Qh_Cq _ (cof_mem s.odd.pos s.J (ct s.L Q)))
  have hq1 : ∀ Q ∈ F, q Q ∈ An s x₀ d := fun Q hQ => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hQ
    refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun k => Finset.mem_Icc.2 (abs_le.1 ?_), ?_⟩
    · have h3 := (s.mem_Cl.1 (fin_sub b (K0 s) σ h1)).2 k
      -- `|t a_k| ≤ |ct Q|_k + t/2`
      have hl := (mem_fin'.1 h1).1
      have h4 := (norm_le_pi_norm ((ct s.L Q : E3) - (ct s.L ⟨s.J, q Q⟩ : E3)) k).trans (h0 Q hQ)
      rw [Pi.sub_apply, Real.norm_eq_abs] at h4
      have h5 : |((ctr s.L Q k : ℤ) : ℝ)| ≤ tJ s * s.Mc := by
        have e1 : ((ctr s.L Q k : ℤ) : ℝ) = (s.L : ℝ) ^ Q.lev * (Q.pos k : ℝ) := by simp only [ctr]; push_cast; rfl
        rw [e1, abs_mul, abs_of_pos (by have := s.L0; positivity)]
        have h6 : |(Q.pos k : ℝ)| ≤ s.Mc := by exact_mod_cast h3
        exact mul_le_mul (lev_tJ hl) h6 (abs_nonneg _) ht.le
      have h6 : |((ctr s.L ⟨s.J, q Q⟩ k : ℤ) : ℝ)| ≤ tJ s * s.Mc + tJ s / 2 := by
        have h7 := abs_sub_abs_le_abs_sub ((ctr s.L ⟨s.J, q Q⟩ k : ℤ) : ℝ) ((ctr s.L Q k : ℤ) : ℝ)
        rw [abs_sub_comm] at h7
        have h8 : |((ctr s.L Q k : ℤ) : ℝ) - ((ctr s.L ⟨s.J, q Q⟩ k : ℤ) : ℝ)| ≤ tJ s / 2 := h4
        linarith
      have e2 : ((ctr s.L ⟨s.J, q Q⟩ k : ℤ) : ℝ) = tJ s * (q Q k : ℝ) := by simp only [ctr, tJ]; push_cast; rfl
      rw [e2, abs_mul, abs_of_pos ht] at h6
      have h9 : |(q Q k : ℝ)| < s.Mc + 1 := by
        have : tJ s * |(q Q k : ℝ)| < tJ s * (s.Mc + 1) := by nlinarith
        exact lt_of_mul_lt_mul_left this ht.le
      have h10 : |q Q k| < (s.Mc : ℤ) + 1 := by exact_mod_cast h9
      omega
    · have h3 := norm_sub_le_norm_sub_add_norm_sub (ct s.L ⟨s.J, q Q⟩ : E3) (ct s.L Q : E3) x₀
      rw [norm_sub_rev (ct s.L ⟨s.J, q Q⟩ : E3) (ct s.L Q : E3)] at h3
      have h4 := h0 Q hQ
      have h5 : ‖(ct s.L Q : E3) - x₀‖ ≤ d + 2 * tJ s := h2
      linarith
  have h1 : ∀ Q ∈ F, vp (tJ s) x₀ (ct s.L Q) * e Q ≤ 6 * (vp (tJ s) x₀ (ct s.L ⟨s.J, q Q⟩) * e Q) := fun Q hQ => by
    have h2 := vp_near ht (x₀ := x₀) (a := 1 / 2) (by norm_num) ((h0 Q hQ).trans (le_of_eq (by ring)))
    have h3 := (vp_pos ht x₀ (ct s.L ⟨s.J, q Q⟩)).le
    have : (1 + 1 / 2 : ℝ) ^ 4 ≤ 6 := by norm_num
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_right this h3)) (he0 Q)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to hq1]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by norm_num)
  have h2 : ∑ Q ∈ F.filter (fun Q => q Q = a), vp (tJ s) x₀ (ct s.L ⟨s.J, q Q⟩) * e Q = vp (tJ s) x₀ (ct s.L ⟨s.J, a⟩) * ∑ Q ∈ F.filter (fun Q => q Q = a), e Q := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun Q hQ => by rw [(Finset.mem_filter.1 hQ).2]
  rw [h2]
  refine mul_le_mul_of_nonneg_left ?_ (vp_pos ht _ _).le
  have h3 : F.filter (fun Q => q Q = a) ⊆ (fin' (St b (K0 s)) σ).filter (InR s.L (zJ s a) (s.L ^ s.J)) := fun Q hQ => by
    obtain ⟨h4, h5⟩ := Finset.mem_filter.1 hQ
    refine Finset.mem_filter.2 ⟨(Finset.mem_filter.1 h4).1, InR_of fun k => ?_⟩
    have h6 := (norm_le_pi_norm ((ct s.L Q : E3) - (ct s.L ⟨s.J, q Q⟩ : E3)) k).trans (h0 Q h4)
    rw [Pi.sub_apply, Real.norm_eq_abs, h5] at h6
    have h7 : |((ctr s.L Q k : ℤ) : ℝ) - ((zJ s a k : ℤ) : ℝ)| ≤ tJ s / 2 := h6
    push_cast
    exact h7.trans (by show tJ s / 2 ≤ tJ s; linarith)
  refine (Finset.sum_le_sum_of_subset_of_nonneg h3 fun Q _ _ => he0 Q).trans (le_of_eq ?_)
  rw [he, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl

end

end FC

end Flow

end ConformalPhi4
