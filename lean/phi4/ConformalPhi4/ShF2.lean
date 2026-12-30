/-
引理 15.12：未揭示的噪声的响应在终块上的界。
-/
import ConformalPhi4.ShF

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

lemma CD.kS_out (D : CD) {L : ℕ} (hL : 0 < L) {c : Blk} {p : ℝ × E3} (hp : p ∈ cel L c) (l : List (Fin 3)) {x : E3} (hx : x ∉ Bc L c) : D.kS l x p = 0 := by
  have h1 : (pw l (D.Sc L c p) : E3 → ℝ) x = 0 := pw_loc (Bc_cpt c).isClosed.isOpen_compl (fun y hy => D.Sc_supp hL c p hy) l x hx
  rw [D.pw_Sc c l p x, indicator_of_mem hp] at h1
  rw [kS, if_pos (Tl_pos hL hp.1)]; exact h1

open Classical in
section

variable {s : SD} {b : Sm} {S : Strat (s.alg b).C} (hS : S.nxt = (s.alg b).nxt) {σ : (s.alg b).C → Yc} {g : Sm} (hg : Cs g)

variable (S σ) in
/-- 未揭示的噪声的响应。 -/
noncomputable def sA : Sm := ∑ c ∈ (Ef S σ)ᶜ, s.D.tc s.L hg c.1

variable (s) in
/-- 响应的常数。 -/
noncomputable def cSh (l : List (Fin 3)) : ℝ := s.D.cN1 ^ 2 / (3 - 2 * s.D.Δ) + s.D.cPl s.L l * (s.L : ℝ) ^ l.length

lemma cSh_nonneg (l : List (Fin 3)) : 0 ≤ cSh s l := by
  have h1 := s.D.cPl_nonneg s.L l; have h2 := s.D.e3; have h3 := s.L0
  unfold cSh; positivity

lemma sA_apply (l : List (Fin 3)) (x : E3) : (pw l (sA S σ hg) : E3 → ℝ) x = ∑ c ∈ (Ef S σ)ᶜ, ∫ p in cel s.L c.1, s.D.Fv (g : E3 → ℝ) p * s.D.kS l x p := by
  rw [sA, map_sum, Submodule.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun c _ => s.D.tc_val s.odd.pos hg c.1 l x

lemma Bc_Infl {c Q : Blk} {x : E3} (h : x ∈ Bc s.L c) (hx : x ∈ Cq s.L Q) : (s.alg b).Infl c Q :=
  (SD.ok (K0 s) b).Sq_infl (Bc_Sq (A := s.alg b) c h) hx

include hS in
/-- 层 `≥ lev Q` 的未揭示的胞腔碰不到 `Q`。 -/
lemma hi_zero {Q : Blk} (hQ : par s.L Q.pos ∉ Ωf S σ (Q.lev + 1)) {c : (s.alg b).C} (hc : c ∈ (Ef S σ)ᶜ) (hl : Q.lev ≤ c.1.lev) {x : E3} (hx : x ∈ Cq s.L Q) (l : List (Fin 3)) :
    ∫ p in cel s.L c.1, s.D.Fv (g : E3 → ℝ) p * s.D.kS l x p = 0 := by
  have h1 : x ∉ Bc s.L c.1 := fun h => Finset.mem_compl.1 hc (infl_mem hS hQ hl (Bc_Infl h hx))
  rw [setIntegral_congr_fun (g := fun _ => (0 : ℝ)) (cel_meas c.1) fun p hp => by
    show s.D.Fv (g : E3 → ℝ) p * s.D.kS l x p = 0
    rw [s.D.kS_out s.odd.pos hp l h1, mul_zero], integral_zero]

include hS in
/-- 层 `≤ lev Q - 2` 的、碰到 `Q` 的胞腔都没有揭示。 -/
lemma lo_all {Q : Blk} (hQ : Fin' (Ωf S σ) s.L Q) {j : ℕ} (hj : j + 2 ≤ Q.lev) {x : E3} (hx : x ∈ Cq s.L Q) {y : E3} (hy : x ∈ Bc s.L (cof s.L j y)) :
    ∃ c ∈ (Ef S σ)ᶜ, c.1 = cof s.L j y := by
  set c := cof s.L j y with hc
  have hcl : c.lev = j := rfl
  have hi : (s.alg b).Infl c Q := Bc_Infl hy hx
  have hk : 1 ≤ Q.lev := by omega
  have hmem : c ∈ s.Cl := by
    refine s.mem_Cl.2 ⟨?_, fun k => ?_⟩
    · have h1 : Q.lev ≤ s.J := by
        by_contra h
        have h2 : Q.pos ∈ Ωf S σ Q.lev := hQ.1
        have h3 : Q.lev ≤ s.J := Om_le s.odd.pos (by omega) h2
        omega
      omega
    · have h1 := VB.Om_Q b (S := S) (σ := σ) hk hQ.1 k
      have h2 : 2 * |ctr s.L c k - ctr s.L Q k| ≤ (2 * s.r + 1) * side s.L c + side s.L Q := hi k
      have h3 := abs_sub_abs_le_abs_sub (ctr s.L c k) (ctr s.L Q k)
      have hL : (180 : ℤ) ≤ s.L := by exact_mod_cast s.large
      have hq : (1 : ℤ) ≤ (s.L : ℤ) ^ c.lev := one_le_pow₀ (by linarith)
      have h4 : |ctr s.L c k| = (s.L : ℤ) ^ c.lev * |c.pos k| := by
        show |(s.L : ℤ) ^ c.lev * c.pos k| = _
        rw [abs_mul, abs_of_pos (by linarith)]
      have h5 : side s.L c = (s.L : ℤ) ^ c.lev := rfl
      have h6 : side s.L Q = (s.L : ℤ) ^ Q.lev := rfl
      have h7 : (s.L : ℤ) ^ 2 ≤ (s.L : ℤ) ^ Q.lev := pow_le_pow_right₀ (by linarith) (by omega)
      have h8 : (s.r : ℤ) ≤ s.L := by unfold SD.r; omega
      have h9 := abs_nonneg (ctr s.L Q k)
      have h10 := s.hM; have h11 := s.hMc
      have h12 : (s.L : ℤ) ^ c.lev * (2 * |c.pos k|) ≤ (s.L : ℤ) ^ c.lev * (s.ρ₀ + 2 * s.r + 1) := by
        have h13 : (s.ρ₀ : ℤ) ≤ (s.L : ℤ) ^ c.lev * s.ρ₀ := le_mul_of_one_le_left (by nlinarith) hq
        rw [h5] at h2
        nlinarith
      have h14 := le_of_mul_le_mul_left h12 (by linarith)
      have h15 : (2 * s.r + 1 : ℤ) ≤ s.ρ₀ := by nlinarith
      omega
  refine ⟨⟨c, hmem⟩, Finset.mem_compl.2 fun h => ?_, rfl⟩
  have h3 : Q.lev ≤ c.lev + 1 := infl_far hS hQ.1 h hi
  omega

/-- 一层的胞腔之并。 -/
lemma cell_un (F : Finset (s.alg b).C) {f : ℝ × E3 → ℝ} (hf : Integrable f (volume : Measure (ℝ × E3))) :
    ∑ c ∈ F, ∫ p in cel s.L c.1, f p = ∫ p in ⋃ c ∈ F, cel s.L c.1, f p :=
  (integral_biUnion_finset F (fun c _ => cel_meas c.1) (fun c _ c' _ h => cel_disj (by have := s.large; omega) fun e => h (Subtype.ext e)) fun c _ => hf.integrableOn).symm

include hS in
/-- **响应在终块上的界。** -/
theorem sA_bd {Q : Blk} (hQ : Fin' (Ωf S σ) s.L Q) (hk : 1 ≤ Q.lev) {x : E3} (hx : x ∈ Cq s.L Q) (l : List (Fin 3)) {G : ℝ} (hG : 0 ≤ G)
    (h0 : ∀ y : E3, ‖y - x‖ ≤ (s.L : ℝ) ^ Q.lev → |(g : E3 → ℝ) y| ≤ G)
    (hl : ∀ y : E3, ‖y - x‖ ≤ (s.L : ℝ) ^ Q.lev → |(pw l g : E3 → ℝ) y| ≤ G * (((s.L : ℝ) ^ Q.lev)⁻¹) ^ l.length) :
    |(pw l (sA S σ hg) : E3 → ℝ) x| ≤ cSh s l * G * ((s.L : ℝ) ^ Q.lev) ^ (3 - 2 * s.D.Δ - l.length) := by
  have hL := s.odd.pos
  have hL1 := s.L1; have hL0 := s.L0
  have he := s.D.e3
  obtain ⟨m, hm⟩ : ∃ m, Q.lev = m + 1 := ⟨Q.lev - 1, by omega⟩
  set F : ℝ × E3 → ℝ := fun p => s.D.Fv (g : E3 → ℝ) p * s.D.kS l x p with hF
  have hFi : Integrable F (volume : Measure (ℝ × E3)) := s.D.Fk_int hg l x
  set A := (Ef S σ)ᶜ with hA
  set u : ℝ := (s.L : ℝ) ^ Q.lev with hu
  have hu1 : 1 ≤ u := one_le_pow₀ hL1.le
  have hu0 : 0 < u := by linarith
  -- 分层
  have e1 : (pw l (sA S σ hg) : E3 → ℝ) x = (∑ j ∈ Finset.range m, ∫ p in ⋃ c ∈ A.filter (fun c => c.1.lev = j), cel s.L c.1, F p) +
      ∫ p in ⋃ c ∈ A.filter (fun c => c.1.lev = m), cel s.L c.1, F p := by
    rw [sA_apply, ← Finset.sum_range_succ (fun j => ∫ p in ⋃ c ∈ A.filter (fun c => c.1.lev = j), cel s.L c.1, F p)]
    have e2 : ∀ j ∈ Finset.range (m + 1), ∫ p in ⋃ c ∈ A.filter (fun c => c.1.lev = j), cel s.L c.1, F p = ∑ c ∈ A.filter (fun c => c.1.lev = j), ∫ p in cel s.L c.1, F p := fun j _ => (cell_un _ hFi).symm
    rw [Finset.sum_congr rfl e2]
    have e3 : ∑ c ∈ A, ∫ p in cel s.L c.1, F p = ∑ c ∈ A.filter (fun c => c.1.lev ∈ Finset.range (m + 1)), ∫ p in cel s.L c.1, F p := by
      refine (Finset.sum_filter_of_ne fun c hc hne => ?_).symm
      by_contra h
      exact hne (hi_zero hS hQ.2 hc (by rw [Finset.mem_range] at h; omega) hx l)
    rw [e3, ← Finset.sum_fiberwise_of_maps_to (s := A.filter fun c => c.1.lev ∈ Finset.range (m + 1)) (t := Finset.range (m + 1)) (g := fun c => c.1.lev) fun c hc => (Finset.mem_filter.1 hc).2]
    refine Finset.sum_congr rfl fun j hj => Finset.sum_congr ?_ fun _ _ => rfl
    ext c; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by rw [h3]; exact hj⟩, h3⟩
  have hUm : ∀ j, MeasurableSet (⋃ c ∈ A.filter (fun c => c.1.lev = j), cel s.L c.1) := fun j => Finset.measurableSet_biUnion _ fun c _ => cel_meas c.1
  have hUs : ∀ j, (⋃ c ∈ A.filter (fun c => c.1.lev = j), cel s.L c.1) ⊆ Tl s.L j ×ˢ (univ : Set E3) := fun j p hp => by
    obtain ⟨c, hc, h1⟩ := mem_iUnion₂.1 hp
    have h2 := (Finset.mem_filter.1 hc).2
    exact ⟨by rw [← h2]; exact h1.1, mem_univ _⟩
  -- 完整的层
  have e4 : ∀ j ∈ Finset.range m, ∫ p in ⋃ c ∈ A.filter (fun c => c.1.lev = j), cel s.L c.1, F p = ∫ p in Tl s.L j ×ˢ (univ : Set E3), F p := fun j hj => by
    have hj' := Finset.mem_range.1 hj
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (CD.lev_meas s.L j) (hUs j) fun p hp => ?_).symm
    show s.D.Fv (g : E3 → ℝ) p * s.D.kS l x p = 0
    have h1 : p ∈ cel s.L (cof s.L j p.2) := ⟨hp.1.1, cof_mem hL j p.2⟩
    by_cases h2 : x ∈ Bc s.L (cof s.L j p.2)
    · obtain ⟨c, hc, h3⟩ := lo_all hS hQ (j := j) (by omega) hx h2
      exact absurd (mem_iUnion₂.2 ⟨c, Finset.mem_filter.2 ⟨hc, by rw [h3]; rfl⟩, by rw [h3]; exact h1⟩) hp.2
    · rw [s.D.kS_out hL h1 l h2, mul_zero]
  rw [e1, Finset.sum_congr rfl e4]
  set B := G * u⁻¹ ^ l.length with hB
  have hB0 : 0 ≤ B := by positivity
  have hrad : ∀ j, j < Q.lev → (s.L : ℝ) ^ (j + 1) / 2 + 1 / 8 ≤ u := fun j hj => by
    have : (s.L : ℝ) ^ (j + 1) ≤ u := pow_le_pow_right₀ hL1.le hj
    linarith
  have b1 : |∑ j ∈ Finset.range m, ∫ p in Tl s.L j ×ˢ (univ : Set E3), F p| ≤ s.D.cN1 ^ 2 * B * s.D.Vj s.L m := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← s.D.sum_Vj hL m, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => s.D.full_bd hL hg l x j hB0 fun y hy => hl y (hy.trans (hrad j ?_))
    have := Finset.mem_range.1 hj; omega
  have b2 : |∫ p in ⋃ c ∈ A.filter (fun c => c.1.lev = m), cel s.L c.1, F p| ≤ s.D.cPl s.L l * ((s.L : ℝ) ^ m) ^ (3 - 2 * s.D.Δ - l.length) * G :=
    s.D.part_bd hL hg l x m hG (fun y hy => h0 y (hy.trans (hrad m (by omega)))) (hUm m) (hUs m)
  have hum : (s.L : ℝ) ^ m = u * (s.L : ℝ)⁻¹ := by rw [hu, hm, pow_succ]; field_simp
  have hum0 : (0 : ℝ) < (s.L : ℝ) ^ m := by positivity
  have humu : (s.L : ℝ) ^ m ≤ u := pow_le_pow_right₀ hL1.le (by omega)
  have b3 : s.D.Vj s.L m ≤ u ^ (3 - 2 * s.D.Δ) / (3 - 2 * s.D.Δ) := by
    unfold Vj; split_ifs
    · positivity
    · exact div_le_div_of_nonneg_right (Real.rpow_le_rpow hum0.le humu he.le) he.le
  have b4 : ((s.L : ℝ) ^ m) ^ (3 - 2 * s.D.Δ - l.length) ≤ (s.L : ℝ) ^ l.length * u ^ (3 - 2 * s.D.Δ - l.length) := by
    rw [Real.rpow_sub hum0 (3 - 2 * s.D.Δ) (l.length : ℝ), Real.rpow_sub hu0 (3 - 2 * s.D.Δ) (l.length : ℝ), Real.rpow_natCast, Real.rpow_natCast]
    have h1 : ((s.L : ℝ) ^ m) ^ (3 - 2 * s.D.Δ) ≤ u ^ (3 - 2 * s.D.Δ) := Real.rpow_le_rpow hum0.le humu he.le
    calc _ ≤ u ^ (3 - 2 * s.D.Δ) / ((s.L : ℝ) ^ m) ^ l.length := div_le_div_of_nonneg_right h1 (by positivity)
      _ = _ := by rw [hum, mul_pow, inv_pow]; field_simp
  have e5 : u⁻¹ ^ l.length * u ^ (3 - 2 * s.D.Δ) = u ^ (3 - 2 * s.D.Δ - l.length) := by
    rw [Real.rpow_sub hu0 (3 - 2 * s.D.Δ) (l.length : ℝ), Real.rpow_natCast, inv_pow]; field_simp
  refine (abs_add_le _ _).trans ((add_le_add b1 b2).trans ?_)
  have hc := s.D.cPl_nonneg s.L l
  calc _ ≤ s.D.cN1 ^ 2 * B * (u ^ (3 - 2 * s.D.Δ) / (3 - 2 * s.D.Δ)) + s.D.cPl s.L l * ((s.L : ℝ) ^ l.length * u ^ (3 - 2 * s.D.Δ - l.length)) * G :=
        add_le_add (mul_le_mul_of_nonneg_left b3 (by positivity)) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b4 hc) hG)
    _ = s.D.cN1 ^ 2 / (3 - 2 * s.D.Δ) * G * (u⁻¹ ^ l.length * u ^ (3 - 2 * s.D.Δ)) + s.D.cPl s.L l * (s.L : ℝ) ^ l.length * G * u ^ (3 - 2 * s.D.Δ - l.length) := by rw [hB]; ring
    _ = _ := by rw [e5]; unfold cSh; ring

include hS in
/-- 水平 0 的终块上没有响应。 -/
theorem sA_zero {Q : Blk} (hQ : Fin' (Ωf S σ) s.L Q) (h0 : Q.lev = 0) {x : E3} (hx : x ∈ Cq s.L Q) (l : List (Fin 3)) : (pw l (sA S σ hg) : E3 → ℝ) x = 0 := by
  rw [sA_apply]
  exact Finset.sum_eq_zero fun c hc => hi_zero hS hQ.2 hc (by omega) hx l

end

end FC

end Flow

end ConformalPhi4
