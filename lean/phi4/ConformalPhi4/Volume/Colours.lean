import ConformalPhi4.Volume.LocalOutput
import Mathlib.Analysis.MeanInequalities

/-! Twenty-seven separated families on the quotient. A normalized AM-GM
bound is the equal-exponent Hölder estimate, also proving integrability. -/
open MeasureTheory ProbabilityTheory Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Polymer Classical

abbrev Colour := Fin 3 → Fin 3
def stripe {a : ℕ} (x : ZMod a) : Fin 3 :=
  if x.val+1 = a then 2 else ⟨x.val % 2,by omega⟩
def colour {a : ℕ} (i : Site a) : Colour := fun d => stripe (i d)

theorem card_colour : Fintype.card Colour = 27 := by
  unfold Colour
  rw [Fintype.card_fun,Fintype.card_fin]; norm_num

variable {a L : ℕ} [NeZero a] {γ : Measure Sm} {D : DCutoff} {d : ℝ}

lemma stripe_eq {x y : ZMod a} (hs : stripe x = stripe y)
    {t : ℤ} (ht : |t| ≤ 1) (he : (t:ZMod a) = x-y) : x = y := by
  have hx := x.val_lt
  have hy := y.val_lt
  have hs' := congrArg Fin.val hs
  apply ZMod.val_injective a
  by_cases h : x.val+1 = a ∨ y.val+1 = a
  · unfold stripe at hs'
    split_ifs at hs' <;> norm_num at hs' <;> omega
  push Not at h
  simp only [stripe,if_neg h.1,if_neg h.2] at hs'
  have hh : ((↑x.val - ↑y.val : ℤ) : ZMod a) = (t:ZMod a) := by
    rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val,he]
  rw [abs_le] at ht
  have hg := eq_of_close hh (by rw [abs_lt]; omega)
  omega

theorem colour_eq {x y : Site a} (h : colour x = colour y) (ht : Adj x y) : x = y := by
  funext i
  obtain ⟨t,ht,he⟩ := ht i
  exact stripe_eq (congrFun h i) ht he

theorem holder27 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Colour → Ω → ℝ)
    (hp : ∀ c x, 0 ≤ f c x)
    (hm : ∀ c, Measurable (f c))
    (hi : ∀ c, Integrable (fun x => f c x ^ (27:ℕ)) μ)
    (hb : ∀ c, (∫ x, f c x ^ (27:ℕ) ∂μ) ≤ 1) :
    Integrable (fun x => ∏ c, f c x) μ ∧ (∫ x, ∏ c, f c x ∂μ) ≤ 1 := by
  let b := fun x => (∑ c, f c x ^ (27:ℕ)) / 27
  have h (x) : (∏ c, f c x) ≤ b x := by
    have hs : (∑ _ : Colour, (1:ℝ)/27) = 1 := by rw [sum_const,card_univ,card_colour]; norm_num
    have e := Real.geom_mean_le_arith_mean_weighted univ (fun _ : Colour => (1:ℝ)/27)
      (fun c => f c x ^ (27:ℕ)) (fun _ _ => by norm_num) hs
      (fun c _ => pow_nonneg (hp c x) _)
    have he (c : Colour) : (f c x ^ (27:ℕ)) ^ ((1:ℝ)/27) = f c x := by
      rw [one_div]
      simpa using Real.pow_rpow_inv_natCast (hp c x) (by decide : (27:ℕ) ≠ 0)
    simp only [he,← mul_sum] at e
    simpa only [b,one_div,div_eq_mul_inv,one_mul,mul_comm,mul_one] using e
  have hu := integrable_finsetSum univ (fun c _ => hi c)
  have ht : Integrable b μ := hu.div_const _
  have hi' := ht.mono' (Finset.measurable_prod _ (fun c _ => hm c)).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (prod_nonneg (fun c _ => hp c x))]; exact h x)
  refine ⟨hi',(integral_mono hi' ht h).trans ?_⟩
  unfold b
  rw [integral_div,integral_finsetSum _ (fun c _ => hi c)]
  refine (div_le_div_of_nonneg_right (sum_le_sum fun c _ => hb c) (by norm_num : (0:ℝ) ≤ 27)).trans ?_
  rw [sum_const,card_univ,card_colour]; norm_num

def LocalReal (L : ℕ) (X : Finset (Site a)) (F : Sm → ℝ) :=
  Measurable[MeasurableSpace.comap (observe (region L X)) inferInstance] F

omit [NeZero a] in
lemma LocalReal.meas {X : Finset (Site a)} {F : Sm → ℝ} (h : LocalReal L X F) :
    Measurable F := by
  unfold LocalReal at h
  obtain ⟨f,hf,rfl⟩ := h.exists_eq_measurable_comp
  exact hf.comp (measurable_observe _)

omit [NeZero a] in
lemma LocalReal.mono {X Y : Finset (Site a)} {F : Sm → ℝ}
    (h : LocalReal L X F) (hs : X ⊆ Y) : LocalReal L Y F := by
  have hi : region L X ⊆ region L Y := by
    rintro _ ⟨u,hu,hx⟩
    exact ⟨u,hs hu,hx⟩
  unfold LocalReal at *
  obtain ⟨f,hf,rfl⟩ := h.exists_eq_measurable_comp
  let : MeasurableSpace Sm := MeasurableSpace.comap (observe (region L Y)) inferInstance
  have hm : Measurable (observe (region L Y)) := Measurable.of_comap_le le_rfl
  exact hf.comp (measurable_pi_lambda _ fun x => (measurable_pi_apply
    (⟨x.val,hi x.property⟩ : region L Y)).comp hm)

theorem separated_product (ha : 3 ≤ a) (hL : 1 ≤ L) (law : ShellLaw D d a L γ)
    (f : Site a → Sm → ℝ) (hm : ∀ i, LocalReal L {i} (f i))
    (hi : ∀ i, Integrable (f i) γ) (hp : ∀ i ζ, 0 ≤ f i ζ)
    (hb : ∀ i, (∫ ζ, f i ζ ∂γ) ≤ 1) (X : Finset (Site a)) {c : Colour}
    (hc : ∀ i ∈ X, colour i = c) :
    Integrable (∏ i ∈ X, f i) γ ∧ (∫ ζ, (∏ i ∈ X, f i) ζ ∂γ) ≤ 1 := by
  have := law.1
  induction X using Finset.induction_on with
  | empty => simp; exact integrable_const _
  | @insert i X hiX ih =>
    obtain ⟨hu,hu'⟩ := ih (fun j hj => hc j (mem_insert_of_mem hj))
    have hap : Apart Adj {i} X := by
      intro x hx y hy hxy
      rw [mem_singleton.mp hx] at hxy
      have he := colour_eq ((hc i (mem_insert_self _ _)).trans (hc y (mem_insert_of_mem hy)).symm) hxy
      exact hiX (he.symm ▸ hy)
    have hm' : LocalReal L X (∏ j ∈ X, f j) := by
      unfold LocalReal
      simp only [show (∏ j ∈ X, f j) = fun ζ => ∏ j ∈ X, f j ζ by ext; simp]
      exact Finset.measurable_prod _ fun j hj => (hm j).mono (singleton_subset_iff.mpr hj)
    have hind : IndepFun (f i) (∏ j ∈ X, f j) γ := by
      have hmi := hm i
      unfold LocalReal at hmi hm'
      obtain ⟨F,hF,he⟩ := hmi.exists_eq_measurable_comp
      obtain ⟨G,hG,hg⟩ := hm'.exists_eq_measurable_comp
      rw [he,hg]
      exact (shell_indep ha hL law hap).comp hF hG
    rw [prod_insert hiX]
    refine ⟨hind.integrable_mul (hi i) hu,?_⟩
    rw [hind.integral_mul_eq_mul_integral (hi i).aestronglyMeasurable hu.aestronglyMeasurable]
    exact (mul_le_one₀ (hb i) (integral_nonneg fun ζ => by
      rw [Finset.prod_apply]; exact prod_nonneg fun j _ => hp j ζ) hu')

theorem colour_bound (ha : 3 ≤ a) (hL : 1 ≤ L) (law : ShellLaw D d a L γ)
    (f : Site a → Sm → ℝ) (hm : ∀ i, LocalReal L {i} (f i))
    (hp : ∀ i ζ, 0 ≤ f i ζ) (b : Site a → ℝ) (hb : ∀ i, 0 < b i)
    (hi : ∀ i, Integrable (fun ζ => f i ζ ^ (27:ℕ)) γ)
    (he : ∀ i, (∫ ζ, f i ζ ^ (27:ℕ) ∂γ) ≤ b i ^ (27:ℕ)) :
    Integrable (fun ζ => ∏ i, f i ζ) γ ∧ (∫ ζ, ∏ i, f i ζ ∂γ) ≤ ∏ i, b i := by
  let u := fun i ζ => f i ζ / b i
  let v := fun i ζ => u i ζ ^ (27:ℕ)
  have hu (i) : LocalReal L {i} (u i) := (hm i).div_const _
  have hv (i) : LocalReal L {i} (v i) := (hu i).pow_const _
  have hp' (i ζ) : 0 ≤ u i ζ := div_nonneg (hp i ζ) (hb i).le
  have hi' (i) : Integrable (v i) γ := by
    simp only [v,u,div_pow]
    exact (hi i).div_const _
  have he' (i) : (∫ ζ, v i ζ ∂γ) ≤ 1 := by
    simp only [v,u,div_pow,integral_div]
    exact div_le_one_of_le₀ (he i) (pow_nonneg (hb i).le _)
  let S := fun c => (univ : Finset (Site a)).filter (fun i => colour i = c)
  let F := fun c ζ => ∏ i ∈ S c, u i ζ
  have hh (c) : Integrable (fun ζ => F c ζ ^ (27:ℕ)) γ ∧
      (∫ ζ, F c ζ ^ (27:ℕ) ∂γ) ≤ 1 := by
    have h := separated_product ha hL law v hv hi' (fun i ζ => pow_nonneg (hp' i ζ) _)
      he' (S c) (c := c) (fun _ hx => (mem_filter.mp hx).2)
    have eq : (fun ζ => F c ζ ^ (27:ℕ)) = ∏ i ∈ S c, v i := by
      funext ζ; rw [Finset.prod_apply]; exact (prod_pow _ _ _).symm
    rw [eq]; exact h
  obtain ⟨h₁,h₂⟩ := holder27 γ F (fun c ζ => prod_nonneg fun i _ => hp' i ζ)
    (fun c => Finset.measurable_prod _ fun i _ => (hu i).meas)
    (fun c => (hh c).1) (fun c => (hh c).2)
  have eq (ζ) : (∏ i, f i ζ) = (∏ c, F c ζ) * ∏ i, b i := by
    unfold F S u
    rw [prod_fiberwise,prod_div_distrib,div_mul_cancel₀ _ (prod_pos (s := univ) (fun i _ => hb i)).ne']
  simp_rw [eq]
  rw [integral_mul_const]
  exact ⟨h₁.mul_const _,mul_le_of_le_one_left (prod_pos (fun i _ => hb i)).le h₂⟩

end
end ConformalPhi4.Volume
