/-
§15.3：揭示算法的具体数据。

`p`：不正则的程度，使 `ω ≤ ϱ L^{5p/3}`、`ω^G ≤ ϱ L^{p/2}` 的最小的 `p`；
`bn`：最粗的场在块附近的范数；`SD.alg`、`SD.sta`：算法的具体实例，依赖最粗的场 `B`。
-/
import ConformalPhi4.CompetG
import ConformalPhi4.Cutoff

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD

/-! ### 最小的指数 -/

lemma ex_pow {L ϱ s : ℝ} (hL : 1 < L) (hϱ : 0 < ϱ) (hs : 0 < s) (u : ℝ) : ∃ n : ℕ, u ≤ ϱ * L ^ (s * (n : ℝ)) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (u / ϱ) (Real.one_lt_rpow hL hs)
  refine ⟨n, ?_⟩
  rw [Real.rpow_mul (by linarith), Real.rpow_natCast]
  rw [div_lt_iff₀ hϱ] at hn; linarith

open Classical in
/-- 使 `u ≤ ϱ L^{sn}` 的最小的 `n`。 -/
noncomputable def lp (L ϱ s u : ℝ) : ℕ := if h : ∃ n : ℕ, u ≤ ϱ * L ^ (s * (n : ℝ)) then Nat.find h else 0

lemma lp_spec {L ϱ s : ℝ} (hL : 1 < L) (hϱ : 0 < ϱ) (hs : 0 < s) (u : ℝ) : u ≤ ϱ * L ^ (s * (lp L ϱ s u : ℝ)) := by
  classical
  have h := ex_pow hL hϱ hs u
  rw [lp, dif_pos h]; exact Nat.find_spec h

lemma lp_le_iff {L ϱ s : ℝ} (hL : 1 < L) (hϱ : 0 < ϱ) (hs : 0 < s) (u : ℝ) (n : ℕ) : lp L ϱ s u ≤ n ↔ u ≤ ϱ * L ^ (s * (n : ℝ)) := by
  classical
  have h := ex_pow hL hϱ hs u
  constructor
  · intro h1
    refine (lp_spec hL hϱ hs u).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL.le ?_) hϱ.le)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) hs.le
  · intro h1; rw [lp, dif_pos h]; exact Nat.find_le h1

/-- `L^{3p}` 由 `u` 控制。 -/
lemma lp_big {L ϱ s : ℝ} (hL : 1 < L) (hϱ : 0 < ϱ) (hs : 0 < s) (u : ℝ) (h : 1 ≤ lp L ϱ s u) : ϱ < u ∧ L ^ (3 * lp L ϱ s u) ≤ L ^ 3 * (u / ϱ) ^ (3 / s) := by
  have hL0 : 0 < L := by linarith
  set n := lp L ϱ s u with hn
  have h1 : ¬ u ≤ ϱ * L ^ (s * ((n - 1 : ℕ) : ℝ)) := fun h2 => by
    have := (lp_le_iff hL hϱ hs u (n - 1)).2 h2; omega
  push Not at h1
  have h2 : (1 : ℝ) ≤ L ^ (s * ((n - 1 : ℕ) : ℝ)) := Real.one_le_rpow hL.le (by positivity)
  refine ⟨lt_of_le_of_lt (le_mul_of_one_le_right hϱ.le h2) h1, ?_⟩
  have h3 : L ^ (s * ((n - 1 : ℕ) : ℝ)) ≤ u / ϱ := by rw [le_div_iff₀ hϱ]; linarith
  have h4 := Real.rpow_le_rpow (by positivity) h3 (by positivity : 0 ≤ 3 / s)
  rw [← Real.rpow_mul hL0.le, show s * ((n - 1 : ℕ) : ℝ) * (3 / s) = ((3 * (n - 1) : ℕ) : ℝ) by push_cast; field_simp, Real.rpow_natCast] at h4
  have e : L ^ (3 * n) = L ^ 3 * L ^ (3 * (n - 1)) := by rw [← pow_add]; congr 1; omega
  rw [e]; exact mul_le_mul_of_nonneg_left h4 (by positivity)

lemma lp_meas {L ϱ s : ℝ} (hL : 1 < L) (hϱ : 0 < ϱ) (hs : 0 < s) : Measurable (lp L ϱ s) := by
  refine measurable_to_nat fun u₀ => ?_
  have h : ∀ n, MeasurableSet {u | lp L ϱ s u ≤ n} := fun n => by
    simp only [lp_le_iff hL hϱ hs]; exact measurableSet_Iic
  have e : lp L ϱ s ⁻¹' {lp L ϱ s u₀} = {u | lp L ϱ s u ≤ lp L ϱ s u₀} \ (if lp L ϱ s u₀ = 0 then ∅ else {u | lp L ϱ s u ≤ lp L ϱ s u₀ - 1}) := by
    ext u
    simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff]
    split_ifs with h0
    · simp [h0]
    · show _ ↔ lp L ϱ s u ≤ _ ∧ ¬ lp L ϱ s u ≤ _; omega
  rw [e]
  refine (h _).diff ?_
  split_ifs
  · exact MeasurableSet.empty
  · exact h _

/-! ### 最粗的场的范数 -/

/-- `P` 的 `2t` 邻域的截断，`= 1` 于 `|x - ctr P| ≤ t`。 -/
noncomputable def cutP (t : ℝ) (z : E3) : Sm :=
  ml (ml (st1 0 (-t⁻¹) (2 + z 0 / t)) (st1 0 t⁻¹ (2 - z 0 / t))) (ml (ml (st1 1 (-t⁻¹) (2 + z 1 / t)) (st1 1 t⁻¹ (2 - z 1 / t)))
    (ml (st1 2 (-t⁻¹) (2 + z 2 / t)) (st1 2 t⁻¹ (2 - z 2 / t))))

lemma cutP_apply {t : ℝ} (ht : 0 < t) (z x : E3) : (cutP t z : E3 → ℝ) x = ∏ k, (Real.smoothTransition (2 - (x k - z k) / t) * Real.smoothTransition (2 + (x k - z k) / t)) := by
  have e : ∀ k, (st1 k (-t⁻¹) (2 + z k / t) : E3 → ℝ) x * (st1 k t⁻¹ (2 - z k / t) : E3 → ℝ) x =
      Real.smoothTransition (2 - (x k - z k) / t) * Real.smoothTransition (2 + (x k - z k) / t) := fun k => by
    show Real.smoothTransition (-t⁻¹ * x k + (2 + z k / t)) * Real.smoothTransition (t⁻¹ * x k + (2 - z k / t)) = _
    congr 2 <;> field_simp <;> ring
  rw [Fin.prod_univ_three, ← e, ← e, ← e, mul_assoc]; rfl

lemma cutP_one {t : ℝ} (ht : 0 < t) (z x : E3) (h : ∀ k, |x k - z k| ≤ t) : (cutP t z : E3 → ℝ) x = 1 := by
  rw [cutP_apply ht]
  refine Finset.prod_eq_one fun k _ => ?_
  have h1 : |(x k - z k) / t| ≤ 1 := by rw [abs_div, abs_of_pos ht, div_le_one ht]; exact h k
  have h2 := abs_le.1 h1
  rw [Real.smoothTransition.one_of_one_le (by linarith), Real.smoothTransition.one_of_one_le (by linarith), one_mul]

lemma cutP_cpt {t : ℝ} (ht : 0 < t) (z : E3) : Cs (cutP t z) := by
  refine HasCompactSupport.intro (isCompact_univ_pi fun k : Fin 3 => isCompact_Icc (a := z k - 2 * t) (b := z k + 2 * t)) fun x hx => ?_
  rw [Set.mem_pi] at hx
  push Not at hx
  obtain ⟨k, _, hk⟩ := hx
  rw [cutP_apply ht]
  refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
  rw [mem_Icc, not_and_or, not_le, not_le] at hk
  rcases hk with hk | hk
  · rw [Real.smoothTransition.zero_of_nonpos (x := 2 + (x k - z k) / t), mul_zero]
    have : (x k - z k) / t ≤ -2 := by rw [div_le_iff₀ ht]; linarith
    linarith
  · rw [Real.smoothTransition.zero_of_nonpos (x := 2 - (x k - z k) / t), zero_mul]
    have : 2 ≤ (x k - z k) / t := by rw [le_div_iff₀ ht]; linarith
    linarith

/-- 最粗的场在点 `z` 附近的范数，单位是 `t`。 -/
noncomputable def bn (Δ : ℝ) (n : ℕ) (t : ℝ) (z : E3) (B : Sm) : ℝ := ∑ l ∈ wds n, t ^ (Δ + l.length) * (Nl l (ml (cutP t z) B)).toReal

lemma bn_nonneg {Δ : ℝ} {n : ℕ} {t : ℝ} (ht : 0 ≤ t) (z : E3) (B : Sm) : 0 ≤ bn Δ n t z B :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.rpow_nonneg ht _) ENNReal.toReal_nonneg

lemma ml_meas_right (a : Sm) : Measurable (ml a) := meas_iff.2 fun y => (ev_meas_at y).const_mul _

lemma bn_meas (Δ : ℝ) (n : ℕ) (t : ℝ) (z : E3) : Measurable (bn Δ n t z) :=
  Finset.measurable_sum _ fun l _ => (((Nl_meas l).comp (ml_meas_right _)).ennreal_toReal).const_mul _

/-- 与在开集上为一的函数相乘不改变导数。 -/
lemma pw_congr_on {U : Set E3} (hU : IsOpen U) {f g : Sm} (h : ∀ x ∈ U, (f : E3 → ℝ) x = (g : E3 → ℝ) x) (l : List (Fin 3)) :
    ∀ x ∈ U, (pw l f : E3 → ℝ) x = (pw l g : E3 → ℝ) x := fun x hx => by
  have h1 := pw_loc hU (f := f - g) (fun y hy => by show (f : E3 → ℝ) y - (g : E3 → ℝ) y = 0; rw [h y hy, sub_self]) l x hx
  rw [map_sub] at h1
  exact sub_eq_zero.1 h1

lemma bn_bd {Δ : ℝ} {n : ℕ} {t : ℝ} (ht : 0 < t) (z : E3) (B : Sm) : Bdd {x : E3 | ∀ k, |x k - z k| < t} n (t ^ (-Δ) * bn Δ n t z B) t⁻¹ B := fun l hl x hx => by
  have hU : IsOpen {x : E3 | ∀ k, |x k - z k| < t} := by
    have : {x : E3 | ∀ k, |x k - z k| < t} = ⋂ k, {x : E3 | |x k - z k| < t} := by ext x; simp
    rw [this]; exact isOpen_iInter_of_finite fun k => isOpen_lt (by fun_prop) continuous_const
  have e := pw_congr_on hU (f := ml (cutP t z) B) (g := B) (fun y hy => by
    rw [ml_apply, cutP_one ht z y fun k => (hy k).le, one_mul]) l x hx
  rw [← e]
  have hc : HasCompactSupport (ml (cutP t z) B : E3 → ℝ) := HasCompactSupport.mul_right (cutP_cpt ht z)
  have h1 := sup_Nl hc l x
  have h2 : |(pw l (ml (cutP t z) B) : E3 → ℝ) x| ≤ (Nl l (ml (cutP t z) B)).toReal := by
    rw [Real.enorm_eq_ofReal_abs] at h1
    exact (ENNReal.ofReal_le_iff_le_toReal (Nl_fin hc l)).1 h1
  have h3 : t ^ (Δ + l.length) * (Nl l (ml (cutP t z) B)).toReal ≤ bn Δ n t z B :=
    Finset.single_le_sum (f := fun l : List (Fin 3) => t ^ (Δ + l.length) * (Nl l (ml (cutP t z) B)).toReal)
      (fun _ _ => mul_nonneg (Real.rpow_nonneg ht.le _) ENNReal.toReal_nonneg) (mem_wds.2 hl)
  have h4 : t ^ (-Δ) * t⁻¹ ^ l.length * t ^ (Δ + l.length) = 1 := by
    rw [Real.rpow_add ht, Real.rpow_neg ht.le, Real.rpow_natCast]
    have h6 := Real.rpow_pos_of_pos ht Δ
    have h7 : t⁻¹ ^ l.length * t ^ l.length = 1 := by rw [← mul_pow, inv_mul_cancel₀ ht.ne', one_pow]
    calc _ = ((t ^ Δ)⁻¹ * t ^ Δ) * (t⁻¹ ^ l.length * t ^ l.length) := by ring
      _ = 1 := by rw [h7, inv_mul_cancel₀ h6.ne', one_mul]
  calc _ ≤ (Nl l (ml (cutP t z) B)).toReal := h2
    _ = t ^ (-Δ) * t⁻¹ ^ l.length * (t ^ (Δ + l.length) * (Nl l (ml (cutP t z) B)).toReal) := by rw [← mul_assoc, h4, one_mul]
    _ ≤ t ^ (-Δ) * t⁻¹ ^ l.length * bn Δ n t z B := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

/-- 闭的版本。 -/
lemma bn_bd' {Δ : ℝ} {n : ℕ} {t : ℝ} (ht : 0 < t) (z : E3) (B : Sm) : Bdd {x : E3 | ∀ k, |x k - z k| ≤ t} n (t ^ (-Δ) * bn Δ n t z B) t⁻¹ B := fun l hl x hx => by
  -- 由连续性
  have hc : Continuous fun s : ℝ => |(pw l B : E3 → ℝ) (z + s • (x - z))| := ((sm_cont _).comp (by fun_prop)).abs
  have h1 : Tendsto (fun s : ℝ => |(pw l B : E3 → ℝ) (z + s • (x - z))|) (𝓝[<] 1) (𝓝 |(pw l B : E3 → ℝ) x|) := by
    have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    simpa using this
  refine le_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
  refine bn_bd ht z B l hl _ fun k => ?_
  have e : (z + s • (x - z)) k - z k = s * (x k - z k) := by simp
  rw [e, abs_mul, abs_of_pos hs.1]
  have := hx k
  rcases (abs_nonneg (x k - z k)).eq_or_lt with h | h
  · rw [← h, mul_zero]; exact ht
  · calc s * |x k - z k| < 1 * |x k - z k| := mul_lt_mul_of_pos_right hs.2 h
      _ ≤ t := by rw [one_mul]; exact this

/-! ### 具体的数据 -/

/-- 参数。 -/
structure SD where
  D : CD
  L : ℕ
  J : ℕ
  N : ℕ
  ϱ : ℝ
  /-- 幅度的门限 `a₀ h` -/
  Am : ℝ
  /-- `𝖰 = {2|x| ≤ ρ₀}` -/
  ρ₀ : ℤ
  /-- 第 0 层的块的范围 -/
  M : ℕ
  /-- 胞腔的范围 -/
  Mc : ℕ
  Ds : Finset Pos
  odd : Odd L
  large : 180 ≤ L
  ϱ1 : 1 ≤ ϱ
  hM : ρ₀ ≤ M
  hMc : M + 1 ≤ Mc
  Δ1 : 7 / 10 ≤ D.Δ
  LK : (2 * D.Kρ) ^ 5 ≤ L

namespace SD

variable (s : SD)

lemma L1 : (1 : ℝ) < s.L := by have := s.large; exact_mod_cast (by omega : 1 < s.L)
lemma L0 : (0 : ℝ) < s.L := by have := s.L1; linarith

open Classical in
/-- 有关的胞腔。 -/
noncomputable def Cl : Finset Blk := ((Finset.range (s.J + 1)) ×ˢ (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(s.Mc : ℤ)) s.Mc)).image fun q => ⟨q.1, q.2⟩

lemma mem_Cl {c : Blk} : c ∈ s.Cl ↔ c.lev ≤ s.J ∧ ∀ k, |c.pos k| ≤ s.Mc := by
  simp only [Cl, Finset.mem_image, Finset.mem_product, Finset.mem_range, Fintype.mem_piFinset, Finset.mem_Icc, Prod.exists]
  constructor
  · rintro ⟨i, a, ⟨h1, h2⟩, rfl⟩; exact ⟨Nat.lt_succ_iff.1 h1, fun k => abs_le.2 (h2 k)⟩
  · rintro ⟨h1, h2⟩; exact ⟨c.lev, c.pos, ⟨Nat.lt_succ_iff.2 h1, fun k => abs_le.1 (h2 k)⟩, rfl⟩

open Classical in
/-- `L^J`-块。 -/
noncomputable def Cs : Finset Blk := (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(s.Mc : ℤ)) s.Mc).image fun a => ⟨s.J, a⟩

lemma mem_Cs {P : Blk} : P ∈ s.Cs ↔ P.lev = s.J ∧ ∀ k, |P.pos k| ≤ s.Mc := by
  simp only [Cs, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨a, h2, rfl⟩; exact ⟨rfl, fun k => abs_le.2 (h2 k)⟩
  · rintro ⟨h1, h2⟩; exact ⟨P.pos, fun k => abs_le.1 (h2 k), Blk.ext h1.symm rfl⟩

/-- 不正则的程度。 -/
noncomputable def p (c : Blk) (y : Yc) : ℕ := max (lp s.L s.ϱ (5 / 3) (s.D.om s.L (s.N + 2) c y.1)) (lp s.L s.ϱ (1 / 2) (s.D.om s.L (s.N + 2) c y.2))

lemma p_meas (c : Blk) : Measurable (s.p c) :=
  ((lp_meas s.L1 (by linarith [s.ϱ1]) (by norm_num)).comp ((s.D.om_meas _ c).comp measurable_fst)).max
    ((lp_meas s.L1 (by linarith [s.ϱ1]) (by norm_num)).comp ((s.D.om_meas _ c).comp measurable_snd))

/-- 最粗的场在 `P` 附近的范数。 -/
noncomputable def bQ (B : Sm) (P : Blk) : ℝ := bn s.D.Δ (s.N + 2) ((s.L : ℝ) ^ s.J) (ct s.L P) B

noncomputable def pQ (B : Sm) (P : Blk) : ℕ := lp s.L s.ϱ (5 / 3) (s.bQ B P)

/-- 影响的范围。 -/
def r : ℕ := s.L / 4 + 3

/-- 影响 `Q` 的关系。 -/
def Inf (c Q : Blk) : Prop := ∀ k, 2 * |ctr s.L c k - ctr s.L Q k| ≤ (2 * s.r + 1) * side s.L c + side s.L Q

open Classical in
/-- 层 `≥ lev Q` 的场在 `Q` 的中心处的值。 -/
noncomputable def ampV (B : Sm) (Q : Blk) (σ : {c // c ∈ s.Cl} → Yc) : ℝ := (B : E3 → ℝ) (ct s.L Q) +
  ∑ c ∈ Finset.univ.filter (fun c : {c // c ∈ s.Cl} => Q.lev ≤ c.1.lev ∧ s.Inf c.1 Q), (s.D.Ic s.L c.1 (σ c).1 : E3 → ℝ) (ct s.L Q)

lemma ampV_meas (B : Sm) (Q : Blk) : Measurable (s.ampV B Q) :=
  (Finset.measurable_sum _ fun c _ => (ev_meas_at _).comp ((s.D.Ic_meas c.1).comp (measurable_fst.comp (measurable_pi_apply c)))).const_add _

/-- **算法的具体实例。** -/
noncomputable def alg (B : Sm) : Alg where
  L := s.L
  J := s.J
  odd := s.odd
  large := s.large
  Bx := Fintype.piFinset fun _ => Finset.Icc (-(s.M : ℤ)) s.M
  Cl := s.Cl
  Cl_lev c hc := (s.mem_Cl.1 hc).1
  r := s.r
  r_le := by have := s.large; unfold r; omega
  p := s.p
  p_meas c n := s.p_meas c (measurableSet_singleton n)
  Qs := s.Cl.filter fun Q => 1 ≤ Q.lev
  Qs_lev Q hQ := (Finset.mem_filter.1 hQ).2
  sb j a := (∃ Q ∈ s.Cs, 1 ≤ s.pQ B Q ∧ max 1 (s.J + 1 - s.pQ B Q) ≤ j ∧ ∀ k, 2 * |ctr s.L Q k - ctr s.L ⟨j, a⟩ k| ≤ (4 * s.L + 1) * side s.L Q + side s.L ⟨j, a⟩) ∨
    (1 ≤ j ∧ ∃ d ∈ s.Ds, Tch s.L ⟨0, d⟩ ⟨j, a⟩) ∨ (1 ≤ j ∧ ∃ k, s.ρ₀ < 2 * |ctr s.L ⟨j, a⟩ k| + side s.L ⟨j, a⟩)
  Amp Q σ := s.Am * ((s.L : ℝ) ^ Q.lev) ^ (-s.D.Δ) < |s.ampV B Q σ|
  Amp_meas Q := measurableSet_lt measurable_const (s.ampV_meas B Q).abs
  Amp_dep Q σ τ h := by
    have : s.ampV B Q σ = s.ampV B Q τ := by
      classical
      unfold ampV; congr 1
      refine Finset.sum_congr rfl fun c hc => ?_
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.1 hc
      rw [h c h1 h2]
    rw [this]

/-- 与胞腔无关的坏块。 -/
noncomputable def sta (B : Sm) : (s.alg B).Sta where
  Cs := s.Cs
  Cs_lev P hP := (s.mem_Cs.1 hP).1
  pQ := s.pQ B
  D := s.Ds
  ρ₀ := s.ρ₀
  sb_iff _ _ := Iff.rfl
  Bx_big a ha := by
    have h1 : ¬ ∀ k, a k ∈ Finset.Icc (-(s.M : ℤ)) s.M := fun h => ha (Fintype.mem_piFinset.2 h)
    push Not at h1
    obtain ⟨k, hk⟩ := h1
    refine ⟨k, ?_⟩
    have h2 : ¬ |a k| ≤ s.M := fun h => hk (Finset.mem_Icc.2 (abs_le.1 h))
    have := s.hM
    have := abs_nonneg (a k)
    omega
  Qs_cell Q hQ := (Finset.mem_filter.1 hQ).1

/-! ### 竞争者的具体数据 -/

lemma t0 : (0 : ℝ) < (s.L : ℝ) ^ s.J := by have := s.L0; positivity

lemma pos_le {x : ℝ} {j : ℕ} {m : ℤ} {e : ℝ} (h : |x - (s.L : ℝ) ^ j * m| ≤ e * (s.L : ℝ) ^ j) : |((m : ℤ) : ℝ)| ≤ |x| + e := by
  have hq : (1 : ℝ) ≤ (s.L : ℝ) ^ j := one_le_pow₀ s.L1.le
  have h1 : |(s.L : ℝ) ^ j * m| ≤ |x| + e * (s.L : ℝ) ^ j := by
    have := abs_sub_abs_le_abs_sub ((s.L : ℝ) ^ j * m) x
    rw [abs_sub_comm] at this; linarith
  rw [abs_mul, abs_of_pos (by linarith)] at h1
  have h2 : |x| ≤ |x| * (s.L : ℝ) ^ j := le_mul_of_one_le_right (abs_nonneg _) hq
  by_contra h3
  push Not at h3
  nlinarith

/-- 截断函数的数据。 -/
structure Cut (s : SD) where
  a : Sm
  b : Sm
  z : E3
  r₂ : ℝ
  w : ℝ
  ab : ∀ x : E3, (a : E3 → ℝ) x ^ 2 + (b : E3 → ℝ) x ^ 2 = 1
  b1 : ∀ x : E3, (a : E3 → ℝ) x = 0 → (b : E3 → ℝ) x = 1
  a_out : ∀ x : E3, r₂ < ‖x - z‖ → (a : E3 → ℝ) x = 1
  a_bd : Bdd univ (s.N + 2) 1 w⁻¹ a
  b_bd : Bdd univ (s.N + 2) 1 w⁻¹ b
  w1 : (s.L : ℝ) ^ (s.J + 1) ≤ w
  big : ‖z‖ + r₂ + 10 * (s.L : ℝ) ^ (s.J + 1) + 2 ≤ s.Mc

variable {s} (K : Cut s)

lemma Cut.le_Mc {x : E3} (h : ‖x - K.z‖ ≤ K.r₂ + 10 * (s.L : ℝ) ^ (s.J + 1)) (k : Fin 3) : |x k| + 2 ≤ s.Mc := by
  have h1 := norm_le_pi_norm x k
  rw [Real.norm_eq_abs] at h1
  have h2 := norm_sub_norm_le x K.z
  have := K.big; linarith

open Classical in
/-- 单位分解。 -/
noncomputable def et (s : SD) (Q : Blk) : Sm := if Q.lev = s.J then etS ((s.L : ℝ) ^ s.J) Q else 0

lemma ctr_top {Q : Blk} (h : Q.lev = s.J) (k : Fin 3) : ((ctr s.L Q k : ℤ) : ℝ) = (s.L : ℝ) ^ s.J * ((Q.pos k : ℤ) : ℝ) := by
  simp only [ctr, h]; push_cast; rfl

/-- **竞争者的具体数据。** -/
noncomputable def cpt (B : Sm) : Cpt (s.alg B) (s.sta B) where
  D := s.D
  B := B
  a := K.a
  b := K.b
  et := s.et
  z := K.z
  r₂ := K.r₂
  ab := K.ab
  b1 := K.b1
  a_out := K.a_out
  cl_big j hj y hy := by
    refine s.mem_Cl.2 ⟨hj, fun k => ?_⟩
    have h1 := K.le_Mc hy k
    have h2 := Qh_dist (cof_mem (L := s.L) s.odd.pos j y) k
    have h3 := s.pos_le (x := y k) (j := j) (m := (cof s.L j y).pos k) (e := 1 / 2) (by
      have e : ((ctr s.L (cof s.L j y) k : ℤ) : ℝ) = (s.L : ℝ) ^ j * ((cof s.L j y).pos k : ℤ) := by simp only [ctr]; push_cast; rfl
      rw [← e]; exact h2.trans (le_of_eq (by show (s.L : ℝ) ^ j / 2 = _; ring)))
    have h4 : |(((cof s.L j y).pos k : ℤ) : ℝ)| ≤ (s.Mc : ℝ) := by linarith
    exact_mod_cast h4
  et_sum x hx := by
    rw [Finset.sum_congr rfl fun Q hQ => by rw [et, if_pos (s.mem_Cs.1 hQ).1]]
    exact etS_sum s.t0 s.J s.Cs (fun Q hQ => (s.mem_Cs.1 hQ).1) x fun Q hQ h => s.mem_Cs.2 ⟨hQ, fun k => by
    have h1 := K.le_Mc (x := x) (by have : (0 : ℝ) ≤ 10 * (s.L : ℝ) ^ (s.J + 1) := by have := s.L0; positivity
                                    linarith) k
    have h3 := s.pos_le (x := x k) (j := s.J) (m := Q.pos k) (e := 1) (by rw [one_mul]; exact h k)
    have h4 : |((Q.pos k : ℤ) : ℝ)| ≤ (s.Mc : ℝ) := by linarith
    exact_mod_cast h4⟩
  et_supp Q x h k := by
    unfold et at h
    split_ifs at h with h1
    · show |x k - ((ctr s.L Q k : ℤ) : ℝ)| ≤ (s.L : ℝ) ^ s.J
      rw [ctr_top h1]; exact etS_supp s.t0 Q x h k
    · exact absurd rfl h

/-- 单位分解的常数。 -/
noncomputable def Ce (n : ℕ) : ℝ := (etS_bdd (n + 2)).choose

lemma Ce_spec (n : ℕ) : 1 ≤ Ce n ∧ ∀ (t : ℝ), 0 < t → ∀ Q : Blk, Bdd univ (n + 2) (Ce n) t⁻¹ (etS t Q) := (etS_bdd (n + 2)).choose_spec

/-- **具体数据满足全部条件。** -/
theorem ok (B : Sm) : (cpt K B).Ok s.N K.w s.ϱ (Ce s.N) (s.bQ B) where
  Δ1 := s.Δ1
  LK := s.LK
  r1 := by show s.L + 8 ≤ 4 * s.r; unfold r; omega
  w1 := K.w1
  ϱ1 := s.ϱ1
  Ce1 := (Ce_spec s.N).1
  a_bd := K.a_bd
  b_bd := K.b_bd
  om1 c _ y := (lp_spec s.L1 (by linarith [s.ϱ1]) (by norm_num) _).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le s.L1.le
    (mul_le_mul_of_nonneg_left (by exact_mod_cast le_max_left _ _) (by norm_num))) (by linarith [s.ϱ1]))
  om2 c _ y := by
    refine (lp_spec s.L1 (by linarith [s.ϱ1]) (show (0 : ℝ) < 1 / 2 by norm_num) _).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le s.L1.le ?_) (by linarith [s.ϱ1]))
    have h : (lp s.L s.ϱ (1 / 2) (s.D.om s.L (s.N + 2) c y.2) : ℝ) ≤ ((s.p c y : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
    show 1 / 2 * (lp s.L s.ϱ (1 / 2) (s.D.om s.L (s.N + 2) c y.2) : ℝ) ≤ ((s.p c y : ℕ) : ℝ) / 2
    linarith
  et_bd Q := by
    show Bdd univ (s.N + 2) (Ce s.N) ((s.L : ℝ) ^ s.J)⁻¹ (s.et Q)
    unfold et; split_ifs
    · exact (Ce_spec s.N).2 _ s.t0 Q
    · exact Bdd.zero (by linarith [(Ce_spec s.N).1]) (inv_nonneg.2 s.t0.le)
  bQ0 P := bn_nonneg s.t0.le _ _
  B_bd P _ := bn_bd' s.t0 (ct s.L P) B
  bQ1 P _ := lp_spec s.L1 (by linarith [s.ϱ1]) (by norm_num) _
  Cs_big P hP := by
    rintro ⟨x, hx, hx2⟩
    refine s.mem_Cs.2 ⟨hP, fun k => ?_⟩
    have h1 := hx k
    have h1' : |x k - (s.L : ℝ) ^ s.J * ((P.pos k : ℤ) : ℝ)| ≤ 1 / 2 * (s.L : ℝ) ^ s.J := by
      have e := ctr_top (s := s) hP k
      rw [← e]; refine h1.trans (le_of_eq ?_)
      show (s.L : ℝ) ^ P.lev / 2 = _; rw [show P.lev = s.J from hP]; ring
    have h2 := s.pos_le h1'
    have h3 : 2 * |x k| ≤ (s.ρ₀ : ℝ) := hx2 k
    have h4 : (s.ρ₀ : ℝ) ≤ s.M := by exact_mod_cast s.hM
    have h5 : (s.M : ℝ) + 1 ≤ s.Mc := by exact_mod_cast s.hMc
    have h6 : |((P.pos k : ℤ) : ℝ)| ≤ (s.Mc : ℝ) := by
      have := abs_nonneg (x k); linarith
    exact_mod_cast h6

end SD

end FC

end Flow

end ConformalPhi4
