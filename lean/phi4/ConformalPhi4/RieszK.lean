/-
幂函数核 `|z|₂^{-a}` 与光滑紧支函数的卷积 `Kc a κ`：光滑，导数落在 `κ` 上，`|∂^l (Kc a κ)(x)| ≤ C (1+‖x‖)^{-a-|l|}`。
-/
import ConformalPhi4.Newton

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal Convolution

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

/-- 乘以坐标。 -/
noncomputable def mx (ν : Fin 3) : Sm →ₗ[ℝ] Sm where
  toFun f := ⟨fun x => x ν * (f : E3 → ℝ) x, (sm (crdS ν)).mul (sm f)⟩
  map_add' f g := by ext x; show x ν * ((f : E3 → ℝ) x + (g : E3 → ℝ) x) = _; rw [mul_add]; rfl
  map_smul' c f := by ext x; show x ν * (c * (f : E3 → ℝ) x) = c * (x ν * (f : E3 → ℝ) x); ring

lemma mx_apply (ν : Fin 3) (f : Sm) (x : E3) : (mx ν f : E3 → ℝ) x = x ν * (f : E3 → ℝ) x := rfl

lemma pd_mx (i ν : Fin 3) (f : Sm) : pd i (mx ν f) = mx ν (pd i f) + if i = ν then f else 0 := by
  ext x
  have k1 : HasFDerivAt (fun x : E3 => x ν) (ContinuousLinearMap.proj ν : E3 →L[ℝ] ℝ) x := hasFDerivAt_apply (𝕜 := ℝ) ν x
  have k3 : HasFDerivAt (mx ν f : E3 → ℝ) _ x := k1.mul (sm_diff f x).hasFDerivAt
  rw [pd_apply, k3.fderiv]
  show _ = x ν * (pd i f : E3 → ℝ) x + ((if i = ν then f else 0 : Sm) : E3 → ℝ) x
  rw [pd_apply]
  by_cases h : i = ν
  · subst h; simp
  · simp [h, Pi.single_apply, Ne.symm h]

/-- 去掉一个字母 `ν`。 -/
def der (ν : Fin 3) : List (Fin 3) → List (List (Fin 3))
  | [] => []
  | i :: l => (if i = ν then [l] else []) ++ (der ν l).map (i :: ·)

lemma der_len (ν : Fin 3) : ∀ (l m : List (Fin 3)), m ∈ der ν l → m.length + 1 = l.length
  | [], m, h => by simp [der] at h
  | i :: l, m, h => by
    rw [der, List.mem_append] at h
    rcases h with h | h
    · split_ifs at h
      · rw [List.mem_singleton] at h; rw [h]; rfl
      · simp at h
    · obtain ⟨m', h1, rfl⟩ := List.mem_map.1 h
      have := der_len ν l m' h1
      simp only [List.length_cons]; omega

lemma pw_mx (ν : Fin 3) (f : Sm) : ∀ l, pw l (mx ν f) = mx ν (pw l f) + ((der ν l).map fun m => pw m f).sum
  | [] => by simp [der]
  | i :: l => by
    rw [pw_cons, pw_mx ν f l, map_add, pd_mx, pw_cons, add_assoc, der, List.map_append, List.sum_append, List.map_map, map_list_sum, List.map_map]
    congr 2
    split_ifs <;> simp

lemma pw_snoc (l : List (Fin 3)) (ν : Fin 3) (f : Sm) : pw (l ++ [ν]) f = pw l (pd ν f) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.cons_append, pw_cons, ih, pw_cons]

lemma pd_Rp' (a p : ℝ) (ha : 0 < a) (ν : Fin 3) : pd ν (Rp a p ha) = (2 * p) • mx ν (Rp a (p - 1) ha) := by
  ext x
  rw [pd_Rp]
  show _ = 2 * p * (x ν * (r2 x + a ^ 2) ^ (p - 1)); ring

lemma crd_le (ν : Fin 3) (x : E3) (a : ℝ) : |x ν| ≤ (r2 x + a ^ 2) ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  refine Real.abs_le_sqrt ?_
  have : x ν ^ 2 ≤ r2 x := Finset.single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ ν)
  nlinarith [sq_nonneg a]

lemma list_abs {ι : Type*} (L : List ι) (F : ι → Sm) (x : E3) {B : ℝ} (h : ∀ m ∈ L, |(F m : E3 → ℝ) x| ≤ B) :
    |((L.map F).sum : E3 → ℝ) x| ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons m L ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h m List.mem_cons_self
    have h2 := ih fun m' hm' => h m' (List.mem_cons_of_mem _ hm')
    generalize (L.map F).sum = S at h2 ⊢
    show |(F m : E3 → ℝ) x + (S : E3 → ℝ) x| ≤ _
    refine (abs_add_le _ _).trans ?_
    push_cast; linarith

/-- `|∂^l (|x|²+a²)^p| ≤ C (|x|²+a²)^{p-|l|/2}`，`C` 与 `a` 无关。 -/
theorem Rp_bd : ∀ (n : ℕ) (l : List (Fin 3)), l.length = n → ∀ p : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ) (ha : 0 < a) (x : E3),
    |(pw l (Rp a p ha) : E3 → ℝ) x| ≤ C * (r2 x + a ^ 2) ^ (p - n / 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hl p
    rcases List.eq_nil_or_concat l with rfl | ⟨l', ν, rfl⟩
    · refine ⟨1, zero_le_one, fun a ha x => ?_⟩
      have h0 : 0 < r2 x + a ^ 2 := by have := r2_nonneg x; positivity
      rw [List.length_nil] at hl
      rw [pw_nil, ← hl, one_mul]
      show |(r2 x + a ^ 2) ^ p| ≤ _
      rw [abs_of_pos (Real.rpow_pos_of_pos h0 _)]; simp
    · rw [List.concat_eq_append] at hl ⊢
      rw [List.length_append, List.length_singleton] at hl
      obtain ⟨C1, hC1, h1⟩ := ih l'.length (by omega) l' rfl (p - 1)
      have h2 : ∀ m ∈ der ν l', ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ) (ha : 0 < a) (x : E3), |(pw m (Rp a (p - 1) ha) : E3 → ℝ) x| ≤ C * (r2 x + a ^ 2) ^ (p - 1 - ((m.length : ℕ) : ℝ) / 2) :=
        fun m hm => ih m.length (by have := der_len ν l' m hm; omega) m rfl (p - 1)
      choose! C2 hC2 h2 using h2
      set M := ((der ν l').map C2).sum with hM
      have hM0 : 0 ≤ M := List.sum_nonneg fun c hc => by obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hc; exact hC2 m hm
      have hMm : ∀ m ∈ der ν l', C2 m ≤ M := fun m hm => List.single_le_sum (fun c hc => by obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hc; exact hC2 m hm) _ (List.mem_map_of_mem hm)
      refine ⟨2 * |p| * (C1 + (der ν l').length * M), by positivity, fun a ha x => ?_⟩
      have h0 : 0 < r2 x + a ^ 2 := by have := r2_nonneg x; positivity
      rw [pw_snoc, pd_Rp', map_smul, pw_mx]
      show |2 * p * (x ν * (pw l' (Rp a (p - 1) ha) : E3 → ℝ) x + (((der ν l').map fun m => pw m (Rp a (p - 1) ha)).sum : E3 → ℝ) x)| ≤ _
      have k1 : |x ν * (pw l' (Rp a (p - 1) ha) : E3 → ℝ) x| ≤ C1 * (r2 x + a ^ 2) ^ (p - n / 2) := by
        rw [abs_mul]
        calc _ ≤ (r2 x + a ^ 2) ^ (1 / 2 : ℝ) * (C1 * (r2 x + a ^ 2) ^ (p - 1 - (l'.length : ℝ) / 2)) := mul_le_mul (crd_le ν x a) (h1 a ha x) (abs_nonneg _) (by positivity)
          _ = C1 * ((r2 x + a ^ 2) ^ (1 / 2 : ℝ) * (r2 x + a ^ 2) ^ (p - 1 - (l'.length : ℝ) / 2)) := by ring
          _ = _ := by rw [← Real.rpow_add h0]; congr 2; rw [← hl]; push_cast; ring
      have k2 := list_abs (der ν l') (fun m => pw m (Rp a (p - 1) ha)) x (B := M * (r2 x + a ^ 2) ^ (p - n / 2)) fun m hm => by
        refine (h2 m hm a ha x).trans ?_
        have e : p - 1 - (m.length : ℝ) / 2 = p - n / 2 := by
          have := der_len ν l' m hm
          rw [← hl, ← this]; push_cast; ring
        rw [e]; exact mul_le_mul_of_nonneg_right (hMm m hm) (by positivity)
      rw [abs_mul, abs_mul, abs_two]
      calc _ ≤ 2 * |p| * (C1 * (r2 x + a ^ 2) ^ (p - n / 2) + (der ν l').length * (M * (r2 x + a ^ 2) ^ (p - n / 2))) :=
            mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add k1 k2)) (by positivity)
        _ = _ := by ring

/-! ### 卷积 -/

/-- `(Kc a κ)(x) = ∫ |z|^{-a} κ(x - z) dz`，`κ` 光滑紧支，`0 ≤ a < 3`。 -/
noncomputable def Kc (a : ℝ) (κ : Sm) : Sm :=
  open Classical in if h : Cs κ ∧ 0 ≤ a ∧ a < 3 then
    ⟨(fun z : E3 => eu z ^ (-a)) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (κ : E3 → ℝ),
      h.1.contDiff_convolution_right (n := (⊤ : ℕ∞)) _ (eu_li h.2.1 h.2.2) (sm κ)⟩ else 0

variable {a : ℝ} {κ : Sm}

lemma Kc_apply (h : Cs κ) (h0 : 0 ≤ a) (h3 : a < 3) (x : E3) : (Kc a κ : E3 → ℝ) x = ∫ z, eu z ^ (-a) * (κ : E3 → ℝ) (x - z) := by
  rw [Kc, dif_pos ⟨h, h0, h3⟩]; rfl

lemma Kc_int (h : Cs κ) (h0 : 0 ≤ a) (h3 : a < 3) (x : E3) : Integrable (fun z => eu z ^ (-a) * (κ : E3 → ℝ) (x - z)) volume :=
  eu_mul h0 h3 ((sm_cont κ).comp (continuous_const.sub continuous_id)) (h.comp_homeomorph (Homeomorph.subLeft x))

lemma Kc_apply' (h : Cs κ) (h0 : 0 ≤ a) (h3 : a < 3) (x : E3) : (Kc a κ : E3 → ℝ) x = ∫ z, (κ : E3 → ℝ) z * eu (x - z) ^ (-a) := by
  rw [Kc_apply h h0 h3, ← integral_sub_left_eq_self _ _ x]
  simp only [sub_sub_cancel]
  exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)

lemma pd_Kc (h : Cs κ) (h0 : 0 ≤ a) (h3 : a < 3) (ν : Fin 3) : pd ν (Kc a κ) = Kc a (pd ν κ) := by
  ext x
  have h1 := h.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) (eu_li h0 h3) (sm1 κ) x
  have h2 : (Kc a κ : E3 → ℝ) = (fun z : E3 => eu z ^ (-a)) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (κ : E3 → ℝ) := by
    rw [Kc, dif_pos ⟨h, h0, h3⟩]
  rw [pd_apply, h2, h1.fderiv, convolution_def, Kc_apply (pd_cpt h ν) h0 h3]
  have h4 : ConvolutionExistsAt (fun z : E3 => eu z ^ (-a)) (fderiv ℝ (κ : E3 → ℝ)) x ((ContinuousLinearMap.mul ℝ ℝ).precompR E3) volume :=
    (h.fderiv (𝕜 := ℝ)).convolutionExists_right _ (eu_li h0 h3) ((sm1 κ).continuous_fderiv one_ne_zero) x
  rw [ContinuousLinearMap.integral_apply h4]
  rfl

lemma pw_Kc (h : Cs κ) (h0 : 0 ≤ a) (h3 : a < 3) (l : List (Fin 3)) : pw l (Kc a κ) = Kc a (pw l κ) := by
  induction l with
  | nil => rfl
  | cons ν l ih => rw [pw_cons, ih, pd_Kc (pw_cpt h l) h0 h3, pw_cons]

/-- 正则化的极限。 -/
lemma Kc_lim (h : Cs κ) (h0 : 0 ≤ a) (h3 : a < 3) (x : E3) :
    Tendsto (fun δ : ℝ => ∫ z, (κ : E3 → ℝ) z * (r2 (x - z) + δ ^ 2) ^ (-(a / 2))) (𝓝[>] 0) (𝓝 ((Kc a κ : E3 → ℝ) x)) := by
  rw [Kc_apply' h h0 h3]
  have hae : ∀ᵐ z : E3, z ≠ x := by simp [ae_iff, measure_singleton]
  have hI : Integrable (fun z => (κ : E3 → ℝ) z * eu (x - z) ^ (-a)) volume := by
    have := (Kc_int h h0 h3 x).comp_sub_left x
    simp only [sub_sub_cancel] at this
    exact this.congr (ae_of_all _ fun z => mul_comm _ _)
  have key : ∀ z, z ≠ x → 0 < r2 (x - z) ∧ eu (x - z) ^ (-a) = r2 (x - z) ^ (-(a / 2)) := fun z hz => by
    have hz2 := r2_nonneg (x - z)
    refine ⟨by rw [← eu_sq]; have := eu_pos (sub_ne_zero.2 hz.symm); positivity, ?_⟩
    rw [eu, Real.sqrt_eq_rpow, ← Real.rpow_mul hz2]; congr 1; ring
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖(κ : E3 → ℝ) z * eu (x - z) ^ (-a)‖) ?_ ?_ hI.norm ?_
  · refine eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) => ?_
    exact ((sm_cont κ).mul ((sm_cont (Rp δ (-(a / 2)) hδ)).comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · refine eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) => ?_
    filter_upwards [hae] with z hz
    obtain ⟨k1, k2⟩ := key z hz
    rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [k2, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos k1 (by nlinarith) (by linarith)
  · filter_upwards [hae] with z hz
    obtain ⟨k1, k2⟩ := key z hz
    rw [k2]
    have e : r2 (x - z) = r2 (x - z) + (0 : ℝ) ^ 2 := by ring
    conv in (𝓝 _) => rw [e]
    refine Tendsto.const_mul _ (Tendsto.rpow_const (tendsto_nhdsWithin_of_tendsto_nhds ?_) (Or.inl (by simpa using k1.ne')))
    exact (continuous_const.add (continuous_id.pow 2)).tendsto 0

/-- **衰减**。 -/
theorem Kc_dec (h : Cs κ) (h0 : 0 ≤ a) (h3 : a < 3) (l : List (Fin 3)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E3,
    |(pw l (Kc a κ) : E3 → ℝ) x| ≤ C * (1 + ‖x‖) ^ (-(a + l.length)) := by
  obtain ⟨C1, hC1, h1⟩ := Rp_bd l.length l rfl (-(a / 2))
  obtain ⟨ρ, hρ⟩ := (h.isCompact.isBounded).subset_closedBall (0 : E3)
  set R := max ρ 1 with hR
  have hR1 : 1 ≤ R := le_max_right _ _
  have hκ : ∀ z : E3, (κ : E3 → ℝ) z ≠ 0 → ‖z‖ ≤ R := fun z hz => by
    have := hρ (subset_tsupport _ hz)
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  set I := ∫ z, |(κ : E3 → ℝ) z| with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
  -- 远处
  have far : ∀ x : E3, 4 * R ≤ ‖x‖ → |(pw l (Kc a κ) : E3 → ℝ) x| ≤ C1 * I * (4 : ℝ) ^ (a + l.length) * (1 + ‖x‖) ^ (-(a + l.length)) := by
    intro x hx
    have hs : 0 ≤ a + l.length := by positivity
    rw [pw_Kc h h0 h3]
    refine le_of_tendsto (Kc_lim (pw_cpt h l) h0 h3 x).abs (eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) => ?_)
    have e1 : ∫ z, (pw l κ : E3 → ℝ) z * (r2 (x - z) + δ ^ 2) ^ (-(a / 2)) = (cvl κ (pw l (Rp δ (-(a / 2)) hδ)) : E3 → ℝ) x := by
      rw [← pw_cvl_right h, pw_cvl_left h, cvl_apply (pw_cpt h l)]; rfl
    rw [e1]
    refine (cvl_bd h (B := C1 * ((4 : ℝ) ^ (a + l.length) * (1 + ‖x‖) ^ (-(a + l.length)))) fun z hz => ?_).trans (le_of_eq (by rw [← hI]; ring))
    refine (h1 δ hδ (x - z)).trans (mul_le_mul_of_nonneg_left ?_ hC1)
    have k1 : (1 + ‖x‖) / 4 ≤ ‖x - z‖ := by
      have := norm_sub_norm_le x z; have := hκ z hz; linarith
    have k2 : ((1 + ‖x‖) / 4) ^ 2 ≤ r2 (x - z) + δ ^ 2 := by
      have := r2_ge (x - z); have := pow_le_pow_left₀ (by positivity) k1 2; nlinarith [sq_nonneg δ]
    have hneg : -(a / 2) - (l.length : ℝ) / 2 ≤ 0 := by
      have : (0 : ℝ) ≤ l.length := by positivity
      linarith
    calc _ ≤ (((1 + ‖x‖) / 4) ^ 2) ^ (-(a / 2) - (l.length : ℝ) / 2) := Real.rpow_le_rpow_of_nonpos (by positivity) k2 hneg
      _ = ((1 + ‖x‖) / 4) ^ (-(a + l.length)) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
      _ = _ := by
          rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), div_inv_eq_mul, mul_comm]
  -- 近处
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E3) (4 * R)).exists_bound_of_continuousOn (sm_cont (pw l (Kc a κ))).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp; linarith))
  refine ⟨C1 * I * (4 : ℝ) ^ (a + l.length) + M * (1 + 4 * R) ^ (a + l.length), by positivity, fun x => ?_⟩
  have hx0 : (0 : ℝ) ≤ (1 + ‖x‖) ^ (-(a + l.length)) := by positivity
  rcases le_total (4 * R) ‖x‖ with hx | hx
  · refine (far x hx).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hx0)
  · have h2 := hM x (by simpa using hx)
    rw [Real.norm_eq_abs] at h2
    have h3 : 1 ≤ (1 + 4 * R) ^ (a + l.length) * (1 + ‖x‖) ^ (-(a + l.length)) := by
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, one_le_div (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    calc _ ≤ M * ((1 + 4 * R) ^ (a + l.length) * (1 + ‖x‖) ^ (-(a + l.length))) := h2.trans (le_mul_of_one_le_right hM0 h3)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hx0

end FC

end Flow

end ConformalPhi4
