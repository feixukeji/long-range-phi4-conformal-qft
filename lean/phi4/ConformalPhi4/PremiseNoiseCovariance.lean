import ConformalPhi4.PremiseGaussian

/-! 胞腔核的有限和识别为一层的白噪声协方差积分。 -/

open MeasureTheory ProbabilityTheory Finset Set
open scoped InnerProductSpace

namespace ConformalPhi4.Flow.FC

open Tiling ConformalPhi4.Lattice Reveal

/-- Cross pairing of a cell kernel with a spatial derivative of the same kernel. -/
theorem cellKernel_inner_eq_pw (D : CD) {L : ℕ} (hL : 0 < L) (c : Blk) (l : List (Fin 3)) (x y : E3) :
    ⟪(D.ker hL c).k x, ((D.ker hL c).Dw l).k y⟫_ℝ =
      ∫ p in CD.cel L c, D.kS [] x p * D.kS l y p := by
  unfold CD.ker
  rw [Dm.ker_Dw, L2.inner_def, ← integral_indicator (CD.cel_meas c)]
  change (∫ p, ⟪(D.dm hL c).L [] x p, (D.dm hL c).L l y p⟫_ℝ) = _
  apply integral_congr_ae
  filter_upwards [(D.dm hL c).L_ae [] x, (D.dm hL c).L_ae l y] with p hx hy
  rw [hx, hy, D.pw_Sc, D.pw_Sc]
  by_cases hp : p ∈ CD.cel L c
  · have hτ := CD.Tl_pos hL hp.1
    simp [CD.kS, hp, hτ, mul_comm]
  · simp [hp]

/-- 一个胞腔的核内积就是在该胞腔上的白噪声内积。 -/
theorem cellKernel_inner_eq (D : CD) {L : ℕ} (hL : 0 < L) (c : Blk) (x y : E3) :
    ⟪(D.ker hL c).k x, (D.ker hL c).k y⟫_ℝ =
      ∫ p in CD.cel L c, D.kS [] x p * D.kS [] y p :=
  cellKernel_inner_eq_pw D hL c [] x y

private theorem exists_Qh (L : ℕ) (hL : 0 < L) (i : ℕ) (z : E3) :
    ∃ a : Pos, z ∈ CD.Qh L ⟨i, a⟩ := by
  let r : ℝ := (L : ℝ) ^ i
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL
  have hr : 0 < r := pow_pos hLp _
  refine ⟨fun k => ⌊z k / r + 1 / 2⌋, ?_⟩
  intro k _
  have h₁ := Int.floor_le (z k / r + 1 / 2)
  have h₂ := Int.lt_floor_add_one (z k / r + 1 / 2)
  change r * (↑⌊z k / r + 1 / 2⌋ - 1 / 2) ≤ z k ∧
    z k < r * (↑⌊z k / r + 1 / 2⌋ + 1 / 2)
  constructor
  · rw [mul_comm, ← le_div_iff₀ hr]
    linarith
  · rw [mul_comm, ← div_lt_iff₀ hr]
    linarith

private theorem normalized_mem_Qh {L i : ℕ} (hL : 0 < L) {b : Blk} (hb : b.lev = i)
    {x : E3} (hx : x ∈ cb b) : (L : ℝ) ^ i • x ∈ CD.Qh L b := by
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL
  intro k _
  change (L : ℝ) ^ b.lev * (b.pos k - 1 / 2) ≤ (L : ℝ) ^ i * x k ∧
    (L : ℝ) ^ i * x k < (L : ℝ) ^ b.lev * (b.pos k + 1 / 2)
  rw [hb]
  exact ⟨mul_le_mul_of_nonneg_left (hx k).1 (by positivity),
    mul_lt_mul_of_pos_left (hx k).2 (pow_pos hLp _)⟩

private theorem kernelCell_near (D : CD) {L i : ℕ} (hL : 0 < L) {b : Blk} (hb : b.lev = i)
    {x : E3} (hx : x ∈ cb b) {p : ℝ × E3} (hτ : p.1 ∈ CD.Tl L i)
    {a : Pos} (ha : p.2 ∈ CD.Qh L ⟨i, a⟩)
    (hne : D.kS [] ((L : ℝ) ^ i • x) p ≠ 0) :
    a ∈ box b.pos (L / 4 + 4 : ℕ) := by
  let r : ℝ := (L : ℝ) ^ i
  have hLp : (1 : ℝ) ≤ L := by exact_mod_cast (Nat.succ_le_of_lt hL)
  have hr : 1 ≤ r := one_le_pow₀ hLp
  have hrp : 0 < r := zero_lt_one.trans_le hr
  have hτp := CD.Tl_pos hL hτ
  have hτb : p.1 ≤ r * L := by
    simpa only [pow_succ] using CD.Tl_le hL hτ
  have hN : ‖r • x - p.2‖ ≤ p.1 / 4 + 1 / 16 := by
    by_contra! h
    exact hne (by rw [CD.kS, if_pos hτp, D.S_supp hτp h])
  have hQ := normalized_mem_Qh hL hb hx
  apply mem_box.2
  intro k
  have hb₁ : |r * x k - r * (b.pos k : ℝ)| ≤ r / 2 := by
    have h := CD.Qh_dist hQ k
    simpa only [ctr, hb, Int.cast_mul, Int.cast_pow, Int.cast_natCast, r,
      Pi.smul_apply, smul_eq_mul] using h
  have ha₁ : |p.2 k - r * (a k : ℝ)| ≤ r / 2 := by
    have h := CD.Qh_dist ha k
    simpa only [ctr, Int.cast_mul, Int.cast_pow, Int.cast_natCast, r] using h
  have hy₁ : |r * x k - p.2 k| ≤ p.1 / 4 + 1 / 16 :=
    le_trans (norm_le_pi_norm (r • x - p.2) k) hN
  have hd : r * |(a k : ℝ) - b.pos k| ≤ r + p.1 / 4 + 1 / 16 := by
    have he : r * |(a k : ℝ) - b.pos k| =
        |r * (b.pos k : ℝ) - r * (a k : ℝ)| := by
      rw [← mul_sub, abs_mul, abs_of_pos hrp, abs_sub_comm (a k : ℝ)]
    rw [he]
    have ht₁ := abs_sub_le (r * (b.pos k : ℝ)) (r * x k) (r * (a k : ℝ))
    have ht₂ := abs_sub_le (r * x k) (p.2 k) (r * (a k : ℝ))
    have hb₂ : |r * (b.pos k : ℝ) - r * x k| ≤ r / 2 := by
      rw [abs_sub_comm (r * (b.pos k : ℝ))]
      exact hb₁
    linarith
  have hnat : (L : ℝ) ≤ 4 * ((L / 4 : ℕ) : ℝ) + 3 := by
    exact_mod_cast (show L ≤ 4 * (L / 4) + 3 by omega)
  have hlim : |(a k : ℝ) - b.pos k| ≤ ((L / 4 + 4 : ℕ) : ℝ) := by
    apply (mul_le_mul_iff_of_pos_left hrp).1
    refine hd.trans ?_
    push_cast
    nlinarith [mul_nonneg hrp.le (sub_nonneg.mpr hnat)]
  have hlim' : ((|a k - b.pos k| : ℤ) : ℝ) ≤
      ((((L / 4 + 4 : ℕ) : ℤ)) : ℝ) := by
    simpa only [Int.cast_natCast, Int.cast_abs, Int.cast_sub] using hlim
  exact_mod_cast hlim'

/-- A finite family containing the cells at the first point recovers the entire
white-noise pairing with a derivative at a second point. -/
theorem selectedNz_kernel_inner_pw (D : CD) (P : CPar) {L : ℕ} (hL : Odd L) (h180 : 180 ≤ L)
    {i : ℕ} {b : Blk} (hb : b.lev = i) {x : E3} (hx : x ∈ cb b) (y : E3) (l : List (Fin 3))
    (A : Finset Pos) (hA : (Nz D P hL h180 i).nr b ⊆ A) :
    let r := (L : ℝ) ^ i
    ∑ a ∈ A, ⟪(D.ker hL.pos ⟨i, a⟩).k (r • x), ((D.ker hL.pos ⟨i, a⟩).Dw l).k (r • y)⟫_ℝ =
      ∫ τ in CD.Tl L i, ∫ z : E3, (D.S τ : E3 → ℝ) (r • x - z) * (pw l (D.S τ) : E3 → ℝ) (r • y - z) := by
  classical
  let r := (L : ℝ) ^ i
  let f : ℝ × E3 → ℝ := fun p => D.kS [] (r • x) p * D.kS l (r • y) p
  let T : Set (ℝ × E3) := CD.Tl L i ×ˢ Set.univ
  have hf : Integrable f volume := (D.kS_mem [] (r • x)).integrable_mul (D.kS_mem l (r • y))
  have hsub : (⋃ a ∈ A, CD.cel L ⟨i, a⟩) ⊆ T := by
    intro p hp
    obtain ⟨a, _, hpa⟩ := mem_iUnion₂.1 hp
    exact ⟨hpa.1, mem_univ _⟩
  have hsum : ∑ a ∈ A, ⟪(D.ker hL.pos ⟨i, a⟩).k (r • x), ((D.ker hL.pos ⟨i, a⟩).Dw l).k (r • y)⟫_ℝ =
      ∫ p in ⋃ a ∈ A, CD.cel L ⟨i, a⟩, f p := by
    simp_rw [cellKernel_inner_eq_pw]
    symm
    apply integral_biUnion_finset
    · exact fun a _ => CD.cel_meas ⟨i, a⟩
    · exact fun a _ a' _ hne => CD.cel_disj (by omega)
        (fun he => hne (congrArg Blk.pos he))
    · exact fun _ _ => hf.integrableOn
  have hT : MeasurableSet T := (CD.Tl_meas i).prod MeasurableSet.univ
  have hzero : ∀ p ∈ T \ ⋃ a ∈ A, CD.cel L ⟨i, a⟩, f p = 0 := by
    intro p hp
    obtain ⟨a, ha⟩ := exists_Qh L hL.pos i p.2
    have hpa : p ∈ CD.cel L ⟨i, a⟩ := ⟨hp.1.1, ha⟩
    have hz : D.kS [] (r • x) p = 0 := by
      by_contra hne
      have hnear := kernelCell_near D hL.pos hb hx hp.1.1 ha hne
      have hmem : a ∈ (Nz D P hL h180 i).nr b := by
        change a ∈ (if b.lev = i then box b.pos (L / 4 + 4 : ℕ) else ∅)
        rw [if_pos hb]
        exact hnear
      exact hp.2 (Set.mem_iUnion₂.2 ⟨a, hA hmem, hpa⟩)
    simp [f, hz]
  change ∑ a ∈ A, ⟪(D.ker hL.pos ⟨i, a⟩).k (r • x), ((D.ker hL.pos ⟨i, a⟩).Dw l).k (r • y)⟫_ℝ = _
  rw [hsum, ← setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hT.nullMeasurableSet hsub
    (ae_of_all _ hzero)]
  change ∫ p in CD.Tl L i ×ˢ (Set.univ : Set E3), f p = _
  have hfT : Integrable f ((volume : Measure (ℝ × E3)).restrict (CD.Tl L i ×ˢ (Set.univ : Set E3))) := hf.integrableOn
  rw [show (volume : Measure (ℝ × E3)) = (volume : Measure ℝ).prod
    (volume : Measure E3) from Measure.volume_eq_prod ℝ E3, ← Measure.prod_restrict,
    Measure.restrict_univ] at hfT ⊢
  rw [integral_prod f hfT]
  refine setIntegral_congr_fun (CD.Tl_meas i) fun τ hτ => ?_
  simp [f, CD.kS, CD.Tl_pos hL.pos hτ, r]

/-- The undifferentiated two-point pairing. -/
theorem selectedNz_kernel_inner (D : CD) (P : CPar) {L : ℕ} (hL : Odd L) (h180 : 180 ≤ L)
    {i : ℕ} {b : Blk} (hb : b.lev = i) {x : E3} (hx : x ∈ cb b) (y : E3)
    (A : Finset Pos) (hA : (Nz D P hL h180 i).nr b ⊆ A) :
    let r := (L : ℝ) ^ i
    ∑ a ∈ A, ⟪(D.ker hL.pos ⟨i, a⟩).k (r • x), (D.ker hL.pos ⟨i, a⟩).k (r • y)⟫_ℝ =
      ∫ τ in CD.Tl L i, ∫ z : E3, (D.S τ : E3 → ℝ) (r • x - z) * (D.S τ : E3 → ℝ) (r • y - z) :=
  selectedNz_kernel_inner_pw D P hL h180 hb hx y [] A hA

/-- 收集含外场点的块的全部胞腔时，有限求和恢复一整层的白噪声积分。 -/
theorem selectedNz_kernel_square (D : CD) (P : CPar) {L : ℕ} (hL : Odd L) (h180 : 180 ≤ L)
    {i : ℕ} {b : Blk} (hb : b.lev = i) {x : E3} (hx : x ∈ cb b) :
    let r := (L : ℝ) ^ i
    ∑ a ∈ (Nz D P hL h180 i).nr b, ‖(D.ker hL.pos ⟨i, a⟩).k (r • x)‖ ^ 2 =
      ∫ τ in CD.Tl L i, ∫ z : E3, ((D.S τ : E3 → ℝ) (r • x - z)) ^ 2 := by
  dsimp only
  have h := selectedNz_kernel_inner D P hL h180 hb hx x ((Nz D P hL h180 i).nr b) subset_rfl
  dsimp only at h
  simp only [pow_two] at h ⊢
  rw [← h]
  exact sum_congr rfl fun _ _ => by rw [real_inner_self_eq_norm_sq, pow_two]

/-- The normalized cross kernel on a positive layer is the actual Cov141 shell. -/
theorem normalizedNz_kernel_inner_Gk (D : CD) (P : CPar) {L : ℕ} (hL : Odd L) (h180 : 180 ≤ L)
    {i : ℕ} (hi : i ≠ 0) {b : Blk} (hb : b.lev = i) {x : E3} (hx : x ∈ cb b) (y : E3)
    (A : Finset Pos) (hA : (Nz D P hL h180 i).nr b ⊆ A) :
    let r := (L : ℝ) ^ i
    r ^ (2 * D.Δ) *
      (∑ a ∈ A, ⟪(D.ker hL.pos ⟨i, a⟩).k (r • x), (D.ker hL.pos ⟨i, a⟩).k (r • y)⟫_ℝ) =
      Cov141.Gk volume (2 * D.Δ) (Cov141.cv volume D.g) (Cov141.cv volume D.ρ) L r⁻¹ (x - y) := by
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL.pos
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast (Nat.succ_le_of_lt hL.pos)
  have hr := pow_pos hLp i
  dsimp only
  rw [selectedNz_kernel_inner D P hL h180 hb hx y A hA, CD.Tl, if_neg hi, pow_succ]
  exact normalized_shell_covariance D hr hL' x y

/-- 正层的规范涨落单点分布，方差等于 Gk 在原点的值。 -/
theorem normalizedNz_law_Gk (D : CD) (P : CPar) {L : ℕ} (hL : Odd L) (h180 : 180 ≤ L)
    {i : ℕ} (hi : i ≠ 0) {b : Blk} (hb : b.lev = i) {x : E3} (hx : x ∈ cb b) :
    let N := Nz D P hL h180 i
    let r := (L : ℝ) ^ i
    N.P.map (fun sample => r ^ D.Δ * (N.fs (N.nr b) sample : E3 → ℝ) (r • x)) =
      gaussianReal 0 (Cov141.Gk (volume : Measure E3) (2 * D.Δ) (Cov141.cv volume (D.g : E3 → ℝ))
        (Cov141.cv volume (D.ρ : E3 → ℝ)) L r⁻¹ 0).toNNReal := by
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL.pos
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast (Nat.succ_le_of_lt hL.pos)
  have hr : (0 : ℝ) < (L : ℝ) ^ i := pow_pos hLp _
  have hlaw := normalizedNz_law D P hL h180 i ((Nz D P hL h180 i).nr b) x
  dsimp only at hlaw ⊢
  rw [hlaw]
  have hvariance :
      (((L : ℝ) ^ i) ^ D.Δ) ^ 2 *
          (∑ a ∈ (Nz D P hL h180 i).nr b, ‖(D.ker hL.pos ⟨i, a⟩).k ((L : ℝ) ^ i • x)‖ ^ 2) =
        Cov141.Gk (volume : Measure E3) (2 * D.Δ) (Cov141.cv volume (D.g : E3 → ℝ)) (Cov141.cv volume (D.ρ : E3 → ℝ))
          L ((L : ℝ) ^ i)⁻¹ 0 := by
    have hp : (((L : ℝ) ^ i) ^ D.Δ) ^ 2 = ((L : ℝ) ^ i) ^ (2 * D.Δ) := by
      calc
        _ = (((L : ℝ) ^ i) ^ D.Δ) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
        _ = _ := by rw [← Real.rpow_mul hr.le, mul_comm D.Δ]
    rw [hp, selectedNz_kernel_square D P hL h180 hb hx, CD.Tl, if_neg hi, pow_succ]
    simpa only [sub_self, ← pow_two] using normalized_shell_covariance D hr hL' x x
  exact congrArg (fun v : ℝ => gaussianReal 0 v.toNNReal) hvariance

end ConformalPhi4.Flow.FC
