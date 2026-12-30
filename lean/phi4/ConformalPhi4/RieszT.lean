/-
`A = -c⁻¹ Δ H` 的衰减：由 `∫_0^∞ τ^{-4-|l|} (∂^l Δ k)(x/τ) dτ = 0`（`x ≠ 0`）。
-/
import ConformalPhi4.RieszS
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal Convolution RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

/-- `∂^l Δ = Σ_ν ∂^{l ν ν}`。 -/
lemma pw_lap (l : List (Fin 3)) (f : Sm) : pw l (lap f) = ∑ ν, pw (l ++ [ν, ν]) f := by
  rw [lap, map_sum]
  exact Finset.sum_congr rfl fun ν _ => by rw [pw_append]; rfl

lemma lap_scl (c s : ℝ) (f : Sm) : lap (scl c s f) = scl (c * s ^ 2) s (lap f) := by
  rw [lap, lap, map_sum]
  exact Finset.sum_congr rfl fun ν _ => by rw [pd_scl, pd_scl]; congr 1; ring

lemma Dec.lap {a : ℝ} {k : Sm} (h : Dec a k) : Dec (a + 2) (lap k) := fun l => by
  choose C hC h1 using fun ν => h (l ++ [ν, ν])
  refine ⟨∑ ν, C ν, Finset.sum_nonneg fun ν _ => hC ν, fun x => ?_⟩
  rw [pw_lap, sum_ap, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
  refine (h1 ν x).trans (le_of_eq ?_)
  congr 2; rw [List.length_append]; push_cast; norm_num; ring

section one

variable {a : ℝ} (ha : 1 < a) {k : Sm} (hk : Dec a k)

/-- `n + 2 + a - 2 ...`：被积函数 `τ^{-(m)} F(x/τ)`。 -/
noncomputable def gi (m : ℕ) (F : Sm) (x : E3) (τ : ℝ) : ℝ := τ⁻¹ ^ m * (F : E3 → ℝ) (τ⁻¹ • x)

lemma gi_meas (m : ℕ) (F : Sm) : Measurable fun q : E3 × ℝ => gi m F q.1 q.2 :=
  ((measurable_inv.comp measurable_snd).pow_const m).mul ((sm_cont F).measurable.comp ((measurable_inv.comp measurable_snd).smul measurable_fst))

/-- 小 `τ` 处的界：`s - m = a - 2`。 -/
lemma gi_bd {m : ℕ} {F : Sm} {C s : ℝ} (hC : 0 ≤ C) (hs : 0 ≤ s) (hF : ∀ x : E3, |(F : E3 → ℝ) x| ≤ C * (1 + ‖x‖) ^ (-s)) (hsm : s = m + (a - 2)) {x : E3} (hx : x ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    |gi m F x τ| ≤ C * ‖x‖ ^ (-s) * τ ^ (a - 2) := by
  have hx0 := norm_pos_iff.2 hx
  rw [gi, abs_mul, abs_of_pos (by positivity)]
  have h1 : (1 + ‖τ⁻¹ • x‖) ^ (-s) ≤ ‖x‖ ^ (-s) * τ ^ s := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ τ⁻¹)]
    calc _ ≤ (τ⁻¹ * ‖x‖) ^ (-s) := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      _ = _ := by rw [Real.mul_rpow (by positivity) hx0.le, Real.inv_rpow hτ.le, Real.rpow_neg hτ.le, inv_inv, mul_comm]
  calc _ ≤ τ⁻¹ ^ m * (C * (‖x‖ ^ (-s) * τ ^ s)) := by gcongr; exact (hF _).trans (mul_le_mul_of_nonneg_left h1 hC)
    _ = C * ‖x‖ ^ (-s) * (τ⁻¹ ^ m * τ ^ s) := by ring
    _ = _ := by
      congr 1
      rw [hsm, Real.rpow_add hτ, Real.rpow_natCast, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hτ.ne', one_pow, one_mul]

include ha in
lemma pw_i (δ : ℝ) : IntegrableOn (fun τ : ℝ => τ ^ (a - 2)) (Ioc 0 δ) := by
  rcases le_total δ 0 with h | h
  · rw [Ioc_eq_empty (not_lt.2 h)]; exact integrableOn_empty
  · exact (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := δ) (by linarith)).1

include ha in
lemma pw_v {δ : ℝ} (hδ : 0 ≤ δ) : ∫ τ in Ioc 0 δ, τ ^ (a - 2) = δ ^ (a - 1) / (a - 1) := by
  rw [← intervalIntegral.integral_of_le hδ, integral_rpow (Or.inl (by linarith)), show a - 2 + 1 = a - 1 by ring, Real.zero_rpow (by linarith), sub_zero]

include ha in
lemma gi_near {m : ℕ} {F : Sm} {C s : ℝ} (hC : 0 ≤ C) (hs : 0 ≤ s) (hF : ∀ x : E3, |(F : E3 → ℝ) x| ≤ C * (1 + ‖x‖) ^ (-s)) (hsm : s = m + (a - 2)) {x : E3} (hx : x ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    IntegrableOn (gi m F x) (Ioc 0 δ) ∧ |∫ τ in Ioc 0 δ, gi m F x τ| ≤ C * ‖x‖ ^ (-s) * (δ ^ (a - 1) / (a - 1)) := by
  have hi : IntegrableOn (fun τ : ℝ => C * ‖x‖ ^ (-s) * τ ^ (a - 2)) (Ioc 0 δ) := (pw_i ha δ).const_mul _
  have hb : ∀ᵐ τ ∂(volume.restrict (Ioc (0 : ℝ) δ)), ‖gi m F x τ‖ ≤ C * ‖x‖ ^ (-s) * τ ^ (a - 2) :=
    (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun τ hτ => gi_bd hC hs hF hsm hx hτ.1)
  have hm : Measurable (gi m F x) := (gi_meas m F).comp (measurable_const.prodMk measurable_id)
  refine ⟨hi.mono' hm.aestronglyMeasurable hb, ?_⟩
  refine (norm_integral_le_of_norm_le hi hb).trans (le_of_eq ?_)
  rw [integral_const_mul, pw_v ha hδ]

/-- 远处（大 `τ`）的可积性。 -/
lemma gi_far {m : ℕ} (hm2 : 2 ≤ m) {F : Sm} {C : ℝ} (hF : ∀ x : E3, |(F : E3 → ℝ) x| ≤ C) (x : E3) {δ : ℝ} (hδ : 0 < δ) : IntegrableOn (gi m F x) (Ioi δ) := by
  have hneg : -(m : ℝ) < -1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    linarith
  have h1 : IntegrableOn (fun τ : ℝ => C * τ ^ (-(m : ℝ))) (Ioi δ) := (integrableOn_Ioi_rpow_of_lt hneg hδ).const_mul C
  refine h1.mono' ((gi_meas m F).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun τ (hτ : δ < τ) => ?_))
  have hτ0 : 0 < τ := hδ.trans hτ
  rw [Real.norm_eq_abs, gi, abs_mul, abs_of_pos (by positivity), Real.rpow_neg hτ0.le, Real.rpow_natCast, inv_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (hF _) (by positivity)

/-- `H_δ(x) = ∫_δ^∞ τ^{-2} k(x/τ) dτ = δ^{-1} H(x/δ)`。 -/
noncomputable def Hd (δ : ℝ) : Sm := scl δ⁻¹ δ⁻¹ (HH ha hk)

lemma Hd_pw (l : List (Fin 3)) {δ : ℝ} (hδ : 0 < δ) (x : E3) : (pw l (Hd ha hk δ) : E3 → ℝ) x = ∫ τ in Ioi δ, gi (2 + l.length) (pw l k) x τ := by
  rw [Hd, pw_scl, scl_apply, HH_pw]
  have h1 := integral_comp_mul_left_Ioi (gi (2 + l.length) (pw l k) x) 1 hδ
  rw [mul_one, smul_eq_mul] at h1
  have h2 : ∫ τ in Ioi δ, gi (2 + l.length) (pw l k) x τ = δ * ∫ σ in Ioi (1 : ℝ), gi (2 + l.length) (pw l k) x (δ * σ) := by
    rw [h1, ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
  rw [h2, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [gi, mul_inv, mul_pow, smul_smul]
  rw [mul_comm σ⁻¹ δ⁻¹, pow_add δ⁻¹]
  field_simp

lemma Dec.bdd {a : ℝ} (ha : 0 ≤ a) {f : Sm} (h : Dec a f) (l : List (Fin 3)) : ∃ C : ℝ, ∀ x : E3, |(pw l f : E3 → ℝ) x| ≤ C := by
  obtain ⟨C, hC, h1⟩ := h l
  exact ⟨C, fun x => (h1 x).trans (mul_le_of_le_one_right hC (dec_le_one (by positivity) x))⟩

lemma Hd_lap (l : List (Fin 3)) {δ : ℝ} (hδ : 0 < δ) (x : E3) : (pw l (lap (Hd ha hk δ)) : E3 → ℝ) x = ∫ τ in Ioi δ, gi (4 + l.length) (pw l (lap k)) x τ := by
  rw [pw_lap, sum_ap]
  simp only [Hd_pw ha hk _ hδ]
  have hl : ∀ ν : Fin 3, 2 + (l ++ [ν, ν]).length = 4 + l.length := fun ν => by rw [List.length_append]; simp; omega
  simp only [hl]
  rw [← integral_finsetSum _ fun ν _ => ?_]
  · refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    simp only [gi, pw_lap, sum_ap, Finset.mul_sum]
  · obtain ⟨C, hC⟩ := hk.bdd (by linarith) (l ++ [ν, ν])
    exact gi_far (by omega) hC x hδ

end one

/-- 径向。 -/
def Rad (f : E3 → ℝ) : Prop := ∀ x x', eu x = eu x' → f x = f x'

lemma Kc_rad {a : ℝ} {κ : Sm} (h : Cs κ) (h0 : 0 ≤ a) (h3 : a < 3) (hr : Rad (κ : E3 → ℝ)) : Rad (Kc a κ : E3 → ℝ) := fun x x' hx => by
  obtain ⟨R, h1, h2, h4, h5⟩ := ex_rot hx
  rw [Kc_apply h h0 h3, Kc_apply h h0 h3, ← h1.integral_comp' (fun z => eu z ^ (-a) * (κ : E3 → ℝ) (x' - z))]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show eu z ^ (-a) * _ = eu (R z) ^ (-a) * _
  have e1 : eu (R z) = eu z := by have := h2 z 0; rwa [h4, sub_zero, sub_zero] at this
  rw [e1, hr (x - z) (x' - R z) (by rw [← h5, h2])]

section two

variable {a : ℝ} (ha : 1 < a) (ha' : a < 3) {k : Sm} (hk : Dec a k) (hr : Rad (k : E3 → ℝ))

/-- `∫_0^∞ τ^{-2} k(x/τ) dτ`。 -/
noncomputable def KK (k : Sm) (x : E3) : ℝ := ∫ τ in Ioi (0 : ℝ), gi 2 k x τ

include hr in
lemma KK_eq {x : E3} (hx : x ≠ 0) : KK k x = eu x ^ (-1 : ℝ) * KK k e1 := by
  refine hom_rad (fun x x' h => ?_) (fun t x ht => ?_) eu_e1 hx
  · refine setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) => ?_
    simp only [gi]
    rw [hr (τ⁻¹ • x) (τ⁻¹ • x') (by rw [eu_smul (by positivity), eu_smul (by positivity), h])]
  · have h1 := integral_comp_mul_left_Ioi (gi 2 k (t • x)) 0 ht
    rw [mul_zero, smul_eq_mul] at h1
    have h2 : KK k (t • x) = t * ∫ σ in Ioi (0 : ℝ), gi 2 k (t • x) (t * σ) := by
      rw [h1, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]; rfl
    rw [h2, KK, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    simp only [gi, mul_inv, smul_smul, mul_pow]
    rw [mul_comm t⁻¹ σ⁻¹, mul_assoc σ⁻¹, inv_mul_cancel₀ ht.ne', mul_one, Real.rpow_neg_one]
    field_simp

include ha ha' hk hr in
/-- **叠加消失。** -/
theorem T_zero (l : List (Fin 3)) : ∀ᵐ x : E3, x ≠ 0 → ∫ τ in Ioi (0 : ℝ), gi (4 + l.length) (pw l (lap k)) x τ = 0 := by
  set F := pw l (lap k) with hF
  obtain ⟨C, hC, hFb⟩ := hk.lap l
  set s : ℝ := a + 2 + l.length with hs
  have hs0 : 0 ≤ s := by positivity
  have hsm : s = ((4 + l.length : ℕ) : ℝ) + (a - 2) := by rw [hs]; push_cast; ring
  obtain ⟨Cb, hCb⟩ := hk.lap.bdd (by linarith) l
  obtain ⟨C2, hC2, hkb⟩ := hk []
  simp only [pw_nil, List.length_nil, Nat.cast_zero, add_zero] at hkb
  obtain ⟨Cb2, hCb2⟩ := hk.bdd (by linarith) []
  simp only [pw_nil] at hCb2
  set T : E3 → ℝ := fun x => ∫ τ in Ioi (0 : ℝ), gi (4 + l.length) F x τ with hT
  have split : ∀ x : E3, x ≠ 0 → ∀ δ : ℝ, 0 < δ → T x = (pw l (lap (Hd ha hk δ)) : E3 → ℝ) x + ∫ τ in Ioc 0 δ, gi (4 + l.length) F x τ := fun x hx δ hδ => by
    rw [Hd_lap ha hk l hδ, hT, ← Ioc_union_Ioi_eq_Ioi hδ.le]
    show ∫ τ in Ioc 0 δ ∪ Ioi δ, _ = _
    rw [setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (gi_near ha hC hs0 hFb hsm hx hδ.le).1 (gi_far (by omega) hCb x hδ), add_comm]
  have split2 : ∀ x : E3, x ≠ 0 → ∀ δ : ℝ, 0 < δ → KK k x = (Hd ha hk δ : E3 → ℝ) x + ∫ τ in Ioc 0 δ, gi 2 k x τ := fun x hx δ hδ => by
    have := Hd_pw ha hk [] hδ x
    rw [pw_nil] at this
    rw [this, KK, ← Ioc_union_Ioi_eq_Ioi hδ.le]
    rw [setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (gi_near ha hC2 (by linarith) hkb (by push_cast; ring) hx hδ.le).1 (gi_far le_rfl hCb2 x hδ), add_comm]
    rfl
  have hTm : AEStronglyMeasurable (fun x => ∫ τ in Ioc (0 : ℝ) 1, gi (4 + l.length) F x τ) volume := by
    have := (gi_meas (4 + l.length) F).stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) 1))
    exact this.aestronglyMeasurable
  have hU : IsOpen ({0}ᶜ : Set E3) := isOpen_compl_singleton
  have hae : ∀ᵐ x : E3, x ≠ 0 := by simp [ae_iff, measure_singleton]
  -- 局部可积
  have hloc : LocallyIntegrableOn T ({0}ᶜ : Set E3) volume := by
    rw [locallyIntegrableOn_iff hU.isLocallyClosed]
    intro K hK hKc
    obtain ⟨r, hr0, hr1⟩ : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K, r ≤ ‖x‖ := by
      rcases K.eq_empty_or_nonempty with rfl | hne
      · exact ⟨1, one_pos, fun x hx => absurd hx (Set.notMem_empty x)⟩
      · obtain ⟨x₀, hx₀, h1⟩ := hKc.exists_isMinOn hne continuous_norm.continuousOn
        exact ⟨‖x₀‖, norm_pos_iff.2 (hK hx₀), fun x hx => h1 hx⟩
    have e : ∀ x ∈ K, (pw l (lap (Hd ha hk 1)) : E3 → ℝ) x + ∫ τ in Ioc (0 : ℝ) 1, gi (4 + l.length) F x τ = T x := fun x hx => (split x (hK hx) 1 one_pos).symm
    refine IntegrableOn.congr_fun ?_ e hKc.measurableSet
    refine ((sm_cont _).continuousOn.integrableOn_compact hKc).add ?_
    refine Measure.integrableOn_of_bounded (M := C * r ^ (-s) * (1 ^ (a - 1) / (a - 1))) hKc.measure_lt_top.ne hTm ?_
    refine (ae_restrict_iff' hKc.measurableSet).2 (ae_of_all _ fun x hx => ?_)
    refine ((gi_near ha hC hs0 hFb hsm (hK hx) zero_le_one).2).trans ?_
    have : ‖x‖ ^ (-s) ≤ r ^ (-s) := Real.rpow_le_rpow_of_nonpos hr0 (hr1 x hx) (by linarith)
    have h2 : 0 ≤ (1 : ℝ) ^ (a - 1) / (a - 1) := div_nonneg (by positivity) (by linarith)
    gcongr
  refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g hg1 hg2 hg3 => ?_
  -- 试验函数
  set κ : Sm := ⟨g, hg1⟩ with hκ
  set κ' : Sm := scl 1 (-1) κ with hκ'
  have hκc : Cs κ' := by
    have : (κ' : E3 → ℝ) = fun x => g (-x) := by funext x; rw [hκ', scl_apply]; simp [hκ]
    unfold Cs; rw [this]; exact hg2.comp_homeomorph (Homeomorph.neg E3)
  have hκ0 : ∀ m, (pw m κ' : E3 → ℝ) 0 = 0 := fun m => by
    have hV : IsOpen (tsupport (κ' : E3 → ℝ))ᶜ := (isClosed_tsupport _).isOpen_compl
    have h0 : (0 : E3) ∈ (tsupport (κ' : E3 → ℝ))ᶜ := by
      have h1 : (0 : E3) ∉ tsupport g := fun h => (hg3 h) rfl
      have h2 : ∀ᶠ y in 𝓝 (0 : E3), g y = 0 := by
        have := (isClosed_tsupport g).isOpen_compl.mem_nhds h1
        filter_upwards [this] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      rw [mem_compl_iff, notMem_tsupport_iff_eventuallyEq]
      have h3 : Tendsto (fun y : E3 => -y) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg (G := E3)).tendsto 0
      filter_upwards [h3.eventually h2] with y hy
      rw [hκ', scl_apply]; simpa [hκ] using hy
    have key : ∀ m, ∀ y ∈ (tsupport (κ' : E3 → ℝ))ᶜ, (pw m κ' : E3 → ℝ) y = 0 := by
      intro m
      induction m with
      | nil => exact fun y hy => image_eq_zero_of_notMem_tsupport hy
      | cons i m ih => exact fun y hy => pd_loc hV i ih y hy
    exact key m 0 h0
  set Λ : Sm := lap (pw l κ') with hΛ
  have hΛc : Cs Λ := lap_cpt (pw_cpt hκc l)
  -- 分部积分
  have ibp : ∀ δ : ℝ, ∫ x, g x * (pw l (lap (Hd ha hk δ)) : E3 → ℝ) x = ∫ z, (Λ : E3 → ℝ) z * (Hd ha hk δ : E3 → ℝ) (-z) := fun δ => by
    have h1 : (cvl κ' (pw l (lap (Hd ha hk δ))) : E3 → ℝ) 0 = (cvl Λ (Hd ha hk δ) : E3 → ℝ) 0 := by
      rw [← pw_cvl_right hκc, pw_cvl_left hκc, ← lap_cvl (pw_cpt hκc l)]
    rw [cvl_apply hκc, cvl_apply hΛc] at h1
    simp only [zero_sub] at h1
    rw [← h1, ← integral_neg_eq_self]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [hκ', scl_apply]; simp [hκ]
  -- 极限的主项为零
  have main : ∫ z, (Λ : E3 → ℝ) z * KK k (-z) = 0 := by
    have h1 : ∫ z, (Λ : E3 → ℝ) z * KK k (-z) = KK k e1 * ∫ z, eu z ^ (-1 : ℝ) * (Λ : E3 → ℝ) z := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hae] with z hz
      rw [KK_eq hr (neg_ne_zero.2 hz), eu_neg]; ring
    rw [h1, hΛ, newton (pw_cpt hκc l), hκ0]; simp
  have hΛi : Integrable (fun z => |(Λ : E3 → ℝ) z| * ‖z‖ ^ (-a)) volume := by
    obtain ⟨ρ, hρ⟩ := hΛc.isCompact.isBounded.subset_closedBall (0 : E3)
    obtain ⟨M, hM⟩ := (sm_cont Λ).bounded_above_of_compact_support hΛc
    refine ((integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2 ((int_near ha' ρ).const_mul M)).mono' ?_ (ae_of_all _ fun z => ?_)
    · exact ((sm_cont Λ).abs.measurable.mul (measurable_norm.pow_const _)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      by_cases hz : z ∈ Metric.closedBall (0 : E3) ρ
      · rw [indicator_of_mem hz]; exact mul_le_mul_of_nonneg_right (hM z) (by positivity)
      · rw [indicator_of_notMem hz, show (Λ : E3 → ℝ) z = 0 from by by_contra h; exact hz (hρ (subset_tsupport _ h)), abs_zero, zero_mul]
  obtain ⟨r, hr0, hr1⟩ : ∃ r : ℝ, 0 < r ∧ ∀ x : E3, g x ≠ 0 → r ≤ ‖x‖ := by
    rcases (tsupport g).eq_empty_or_nonempty with h0 | hne
    · exact ⟨1, one_pos, fun x hx => absurd (subset_tsupport g hx) (by rw [h0]; exact Set.notMem_empty x)⟩
    · obtain ⟨x₀, hx₀, h1⟩ := hg2.isCompact.exists_isMinOn hne continuous_norm.continuousOn
      exact ⟨‖x₀‖, norm_pos_iff.2 (hg3 hx₀), fun x hx => h1 (subset_tsupport g hx)⟩
  have hgi : Integrable (fun x => |g x|) volume := (hg1.continuous.integrable_of_hasCompactSupport hg2).abs
  -- 误差
  have err : ∀ δ : ℝ, 0 < δ → |∫ x, g x • T x| ≤ (C * r ^ (-s) * (∫ x, |g x|) + C2 * ∫ z, |(Λ : E3 → ℝ) z| * ‖z‖ ^ (-a)) * (δ ^ (a - 1) / (a - 1)) := by
    intro δ hδ
    set e := δ ^ (a - 1) / (a - 1) with he
    have he0 : 0 ≤ e := div_nonneg (by positivity) (by linarith)
    have hgs : ∀ x : E3, g x ≠ 0 → x ≠ 0 := fun x hx h => by have := hr1 x hx; rw [h, norm_zero] at this; linarith
    have i1 : Integrable (fun x => g x * (pw l (lap (Hd ha hk δ)) : E3 → ℝ) x) volume :=
      (hg1.continuous.mul (sm_cont _)).integrable_of_hasCompactSupport hg2.mul_right
    have i2 : Integrable (fun z => (Λ : E3 → ℝ) z * (Hd ha hk δ : E3 → ℝ) (-z)) volume :=
      ((sm_cont Λ).mul ((sm_cont _).comp continuous_neg)).integrable_of_hasCompactSupport (HasCompactSupport.mul_right hΛc)
    have hTb : ∀ x, |g x * (T x - (pw l (lap (Hd ha hk δ)) : E3 → ℝ) x)| ≤ C * r ^ (-s) * e * |g x| := fun x => by
      by_cases hx : g x = 0
      · rw [hx, zero_mul, abs_zero, mul_zero]
      · rw [split x (hgs x hx) δ hδ, add_sub_cancel_left, abs_mul, mul_comm]
        refine mul_le_mul_of_nonneg_right ((gi_near ha hC hs0 hFb hsm (hgs x hx) hδ.le).2.trans ?_) (abs_nonneg _)
        have : ‖x‖ ^ (-s) ≤ r ^ (-s) := Real.rpow_le_rpow_of_nonpos hr0 (hr1 x hx) (by linarith)
        gcongr
    have hTm' : AEStronglyMeasurable T volume := by
      have h1 : AEStronglyMeasurable (fun x => (pw l (lap (Hd ha hk 1)) : E3 → ℝ) x + ∫ τ in Ioc (0 : ℝ) 1, gi (4 + l.length) F x τ) volume := (sm_cont _).aestronglyMeasurable.add hTm
      refine h1.congr ?_
      filter_upwards [hae] with x hx
      exact (split x hx 1 one_pos).symm
    have i3 : Integrable (fun x => g x * (T x - (pw l (lap (Hd ha hk δ)) : E3 → ℝ) x)) volume :=
      (hgi.const_mul (C * r ^ (-s) * e)).mono' (hg1.continuous.aestronglyMeasurable.mul (hTm'.sub (sm_cont _).aestronglyMeasurable)) (ae_of_all _ hTb)
    have hKb : ∀ᵐ z : E3, ‖(Λ : E3 → ℝ) z * (KK k (-z) - (Hd ha hk δ : E3 → ℝ) (-z))‖ ≤ C2 * e * (|(Λ : E3 → ℝ) z| * ‖z‖ ^ (-a)) := by
      filter_upwards [hae] with z hz
      rw [split2 (-z) (neg_ne_zero.2 hz) δ hδ, add_sub_cancel_left, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have := (gi_near (m := 2) ha hC2 (by linarith) hkb (by push_cast; ring) (neg_ne_zero.2 hz) hδ.le).2
      rw [norm_neg] at this
      calc _ ≤ |(Λ : E3 → ℝ) z| * (C2 * ‖z‖ ^ (-a) * e) := mul_le_mul_of_nonneg_left this (abs_nonneg _)
        _ = _ := by ring
    have hKm : AEStronglyMeasurable (fun z : E3 => KK k (-z)) volume := by
      have h1 : AEStronglyMeasurable (fun z : E3 => eu z ^ (-1 : ℝ) * KK k e1) volume := ((eu_meas _).mul_const _).aestronglyMeasurable
      refine h1.congr ?_
      filter_upwards [hae] with z hz
      rw [KK_eq hr (neg_ne_zero.2 hz), eu_neg]
    have i4 : Integrable (fun z => (Λ : E3 → ℝ) z * (KK k (-z) - (Hd ha hk δ : E3 → ℝ) (-z))) volume :=
      (hΛi.const_mul (C2 * e)).mono' ((sm_cont Λ).aestronglyMeasurable.mul (hKm.sub ((sm_cont _).comp continuous_neg).aestronglyMeasurable)) hKb
    have e1 : ∫ x, g x • T x = (∫ x, g x * (T x - (pw l (lap (Hd ha hk δ)) : E3 → ℝ) x)) + ∫ x, g x * (pw l (lap (Hd ha hk δ)) : E3 → ℝ) x := by
      rw [← integral_add i3 i1]
      exact integral_congr_ae (ae_of_all _ fun x => by simp only [smul_eq_mul]; ring)
    have e2 : ∫ z, (Λ : E3 → ℝ) z * (Hd ha hk δ : E3 → ℝ) (-z) = -∫ z, (Λ : E3 → ℝ) z * (KK k (-z) - (Hd ha hk δ : E3 → ℝ) (-z)) := by
      rw [eq_neg_iff_add_eq_zero, ← integral_add i2 i4, ← main]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    rw [e1, ibp, e2]
    have b1 := norm_integral_le_of_norm_le (hgi.const_mul (C * r ^ (-s) * e)) (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hTb x))
    have b2 := norm_integral_le_of_norm_le (hΛi.const_mul (C2 * e)) hKb
    rw [integral_const_mul, Real.norm_eq_abs] at b1 b2
    refine (abs_add_le _ _).trans ((add_le_add b1 ((abs_neg _).le.trans b2)).trans (le_of_eq (by ring)))
  -- `δ → 0`
  have hlim : Tendsto (fun δ : ℝ => (C * r ^ (-s) * (∫ x, |g x|) + C2 * ∫ z, |(Λ : E3 → ℝ) z| * ‖z‖ ^ (-a)) * (δ ^ (a - 1) / (a - 1))) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun δ : ℝ => δ ^ (a - 1)) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 (a - 1) (Or.inr (by linarith))).tendsto
      rw [Real.zero_rpow (by linarith)] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    simpa using (h1.div_const (a - 1)).const_mul (C * r ^ (-s) * (∫ x, |g x|) + C2 * ∫ z, |(Λ : E3 → ℝ) z| * ‖z‖ ^ (-a))
  exact abs_nonpos_iff.1 (ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun δ hδ => err δ hδ))

include ha ha' hk hr in
/-- **`Δ H` 的衰减**：比单独一层多 `|x|^{-(a-1)}`。 -/
theorem A_dec : Dec (a + 2) (lap (HH ha hk)) := fun l => by
  obtain ⟨C, hC, hFb⟩ := hk.lap l
  have h0 := T_zero ha ha' hk hr l
  set F := pw l (lap k) with hF
  set s : ℝ := a + 2 + l.length with hs
  have hs0 : 0 ≤ s := by positivity
  have hsm : s = ((4 + l.length : ℕ) : ℝ) + (a - 2) := by rw [hs]; push_cast; ring
  obtain ⟨Cb, hCb⟩ := hk.lap.bdd (by linarith) l
  have hH1 : Hd ha hk 1 = HH ha hk := by ext x; simp [Hd]
  have eq1 : ∀ x : E3, (pw l (lap (HH ha hk)) : E3 → ℝ) x = ∫ τ in Ioi (1 : ℝ), gi (4 + l.length) F x τ := fun x => by
    rw [← Hd_lap ha hk l one_pos, hH1]
  -- 几乎处处的界
  have hae : ∀ᵐ x : E3, x ≠ 0 → |(pw l (lap (HH ha hk)) : E3 → ℝ) x| ≤ C / (a - 1) * ‖x‖ ^ (-s) := by
    filter_upwards [h0] with x hx hx0
    have h1 := hx hx0
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one (α := ℝ)), setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (gi_near ha hC hs0 hFb hsm hx0 zero_le_one).1 (gi_far (by omega) hCb x one_pos), ← eq1] at h1
    have h2 := (gi_near ha hC hs0 hFb hsm hx0 zero_le_one).2
    rw [Real.one_rpow] at h2
    have h3 : (pw l (lap (HH ha hk)) : E3 → ℝ) x = -∫ τ in Ioc (0 : ℝ) 1, gi (4 + l.length) F x τ := by linarith
    rw [h3, abs_neg]
    refine h2.trans (le_of_eq (by ring))
  have hev : ∀ x : E3, x ≠ 0 → |(pw l (lap (HH ha hk)) : E3 → ℝ) x| ≤ C / (a - 1) * ‖x‖ ^ (-s) := by
    intro x hx
    by_contra hcon
    push Not at hcon
    have hU : IsOpen {y : E3 | y ≠ 0 ∧ C / (a - 1) * ‖y‖ ^ (-s) < |(pw l (lap (HH ha hk)) : E3 → ℝ) y|} := by
      rw [isOpen_iff_mem_nhds]
      rintro y ⟨hy, hy2⟩
      have c1 : ContinuousAt (fun y : E3 => C / (a - 1) * ‖y‖ ^ (-s)) y := 
        continuousAt_const.mul ((continuous_norm (E := E3)).continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.2 hy)))
      exact Filter.Eventually.and (isOpen_ne.mem_nhds hy) (c1.eventually_lt (sm_cont _).abs.continuousAt hy2)
    have h1 : volume {y : E3 | y ≠ 0 ∧ C / (a - 1) * ‖y‖ ^ (-s) < |(pw l (lap (HH ha hk)) : E3 → ℝ) y|} = 0 := by
      refine measure_mono_null (fun y hy => ?_) hae
      rintro h; exact absurd (h hy.1) (not_le.2 hy.2)
    exact absurd h1 (hU.measure_pos volume ⟨x, hx, hcon⟩).ne'
  -- 合并
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E3) 1).exists_bound_of_continuousOn (sm_cont (pw l (lap (HH ha hk)))).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  have hCa : 0 ≤ C / (a - 1) := div_nonneg hC (by linarith)
  refine ⟨(C / (a - 1) + M) * 2 ^ s, by positivity, fun x => ?_⟩
  have hx0 : (0 : ℝ) ≤ (1 + ‖x‖) ^ (-s) := by positivity
  rcases le_total ‖x‖ 1 with hx | hx
  · have h2 := hM x (by simpa using hx)
    rw [Real.norm_eq_abs] at h2
    have h3 : 1 ≤ (2 : ℝ) ^ s * (1 + ‖x‖) ^ (-s) := by
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, one_le_div (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hs0
    calc _ ≤ M * ((2 : ℝ) ^ s * (1 + ‖x‖) ^ (-s)) := h2.trans (le_mul_of_one_le_right hM0 h3)
      _ ≤ _ := by rw [← mul_assoc]; gcongr; exact le_add_of_nonneg_left hCa
  · have hxp : 0 < ‖x‖ := by linarith
    refine (hev x (norm_pos_iff.1 hxp)).trans ?_
    have h3 : ‖x‖ ^ (-s) ≤ 2 ^ s * (1 + ‖x‖) ^ (-s) := by
      have : ((1 + ‖x‖) / 2) ^ (-s) = 2 ^ s * (1 + ‖x‖) ^ (-s) := by
        rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
      rw [← this]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    calc _ ≤ C / (a - 1) * (2 ^ s * (1 + ‖x‖) ^ (-s)) := mul_le_mul_of_nonneg_left h3 hCa
      _ ≤ _ := by rw [← mul_assoc]; gcongr; exact le_add_of_nonneg_right hM0

end two

end FC

end Flow

end ConformalPhi4
