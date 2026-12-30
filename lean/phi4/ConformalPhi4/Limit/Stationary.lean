import ConformalPhi4.Limit.Decompose

/-! 周期截断律的平移不变性及各尺度的平移局部矩。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume
open Abstract (lap)
variable {D : DCutoff} {Δ g μ B : ℝ} {L n m q : ℕ} {v : Law} {f : Test}

theorem cut_lap_tr (hL : 1 ≤ L) (hg : 0 < g)
    (h : D.IsCut Δ g μ L n m q v) (hf : HasCompactSupport f) (y : R3) :
    Integrable (fun φ => Real.exp (φ (Smear.tr y f))) v ∧ lap v (Smear.tr y f) = lap v f := by
  obtain ⟨γ,law⟩ := D.exists_gaussian Δ hL (n+m) q
  have ht : HasCompactSupport (Smear.tr y f) := hf.comp_homeomorph (Homeomorph.subRight y)
  obtain ⟨hi,he⟩ := cut_laplace hL hg h law ht
  let Λ := (L:ℝ)^n
  let t := Λ • WithLp.ofLp y
  have hΛ : 0 < Λ := pow_pos (by exact_mod_cast hL : 0 < (L:ℝ)) _
  have ha := side_positive hL (n+m) q
  have hm := (gibbs_integrable hL hg law μ (side L (n+m) q) (bareSource_BC hΛ Δ hf)).aestronglyMeasurable
  have hm' := hm
  rw [← gaussian_translate law t] at hm'
  refine ⟨hi,?_⟩
  unfold Abstract.lap
  rw [he,(cut_laplace hL hg h law hf).2]
  congr 1
  conv_rhs => rw [← gaussian_translate law t,integral_map (translate_meas t).aemeasurable hm']
  refine integral_congr_ae ?_
  filter_upwards [law.2.2.2.2] with φ hp
  simp only [gibbs,V_translate D Δ g μ ha hp]
  congr 2
  rw [bareSource_smear hΛ,bareSource_smear hΛ]
  conv_lhs => rw [← integral_add_right_eq_self _ y]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [Smear.tr_apply,add_sub_cancel_right,smul_add]
  exact congrArg (fun r => Λ^Δ * r * f x) (translate_apply t φ _).symm

def dLocal (i : ℕ) (c : ℝ) := c • dTest i

lemma dLocal_cs (i : ℕ) (c : ℝ) : HasCompactSupport (dLocal i c) :=
  HasCompactSupport.smul_left (f := fun _ => c) (dTest_compact i)

theorem localAt_moment (hL : 1 ≤ L) (hg : 0 < g)
    (h : D.IsCut Δ g μ L n m q v) (i : ℕ)
    (hb : ∀ c ∈ ({(512^i)⁻¹, -(512^i)⁻¹} : Finset ℝ), lap v (dLocal i c) ≤ B) (y : E3) :
    Integrable (fun φ => |localAt i φ y|) v ∧ (∫ φ, |localAt i φ y| ∂v) ≤ 512^i * (B+B) := by
  let c : ℝ := (512^i)⁻¹
  let F := fun a φ => Real.exp ((φ : Field R3) (Smear.tr (euclid y) (dLocal i a)))
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨hi,hi'⟩ := cut_lap_tr hL hg h (dLocal_cs i c) (euclid y)
  obtain ⟨hj,hj'⟩ := cut_lap_tr hL hg h (dLocal_cs i (-c)) (euclid y)
  have hu : Integrable (fun φ => (512:ℝ)^i * (F c φ + F (-c) φ)) v :=
    (hi.add hj).const_mul _
  have he (a : ℝ) (φ : Field R3) : F a φ = Real.exp (a * localAt i φ y) := by
    have e : Smear.tr (euclid y) (dLocal i a) = a • Smear.tr (euclid y) (dTest i) := by
      ext; rfl
    unfold F; rw [e,map_smul,smul_eq_mul]; rfl
  have ht (φ) : |localAt i φ y| ≤ (512:ℝ)^i * (F c φ + F (-c) φ) := by
    rw [he,he,← inv_mul_le_iff₀ (by positivity : (0:ℝ) < 512^i)]
    have e : c * |localAt i φ y| = |c * localAt i φ y| := by rw [abs_mul,abs_of_pos hc]
    change c * _ ≤ _
    rw [e,neg_mul]
    exact (le_add_of_nonneg_right zero_le_one).trans
      ((Real.add_one_le_exp _).trans (by
        rcases le_total 0 (c * localAt i φ y) with h|h
        · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (Real.exp_pos _).le
        rw [abs_of_nonpos h]; exact le_add_of_nonneg_left (Real.exp_pos _).le))
  have hh : Integrable (fun φ => |localAt i φ y|) v :=
    hu.mono' (FieldBorel.cont_ev _).abs.aestronglyMeasurable (ae_of_all _ fun φ => by
      rw [Real.norm_of_nonneg (abs_nonneg _)]; exact ht φ)
  refine ⟨hh,(integral_mono hh hu ht).trans ?_⟩
  rw [integral_const_mul,integral_add hi hj]
  exact mul_le_mul_of_nonneg_left (add_le_add (hi'.le.trans (hb c (by simp [c])))
    (hj'.le.trans (hb (-c) (by simp [c])))) (by positivity)

def mass4 : ℝ := ∫ x, wt4 x
lemma mass4_nn : 0 ≤ mass4 := integral_nonneg fun x => (wt4_pos x).le

theorem avg4_moment {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [SFinite Q]
    {p : Ω → E3 → ℝ} (hm : Measurable (Function.uncurry p))
    (h : ∀ x, Integrable (fun ω => |p ω x|) Q ∧ (∫ ω, |p ω x| ∂Q) ≤ B) :
    Integrable (fun ω => avg4 (p ω)) Q ∧ (∫ ω, avg4 (p ω) ∂Q) ≤ B * mass4 := by
  let F := fun ω x => |p ω x| * wt4 x
  have hw : Measurable wt4 := (measurable_norm.const_add 1).pow_const _
  have hf : Measurable (Function.uncurry F) := hm.norm.mul (hw.comp measurable_snd)
  have hle (x) : (∫ ω, F ω x ∂Q) ≤ B * wt4 x := by
    unfold F; rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (h x).2 (wt4_pos x).le
  have hi : Integrable (Function.uncurry F) (Q.prod volume) := by
    refine (integrable_prod_iff' hf.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun x => (h x).1.mul_const (wt4 x),?_⟩
    refine (wt4_int.const_mul B).mono' hf.aestronglyMeasurable.prod_swap.norm.integral_prod_right'
      (ae_of_all _ fun x => ?_)
    have hp (ω) : 0 ≤ F ω x := mul_nonneg (abs_nonneg _) (wt4_pos _).le
    simp only [Function.uncurry,Real.norm_of_nonneg (hp _)]
    rw [Real.norm_of_nonneg (integral_nonneg hp)]
    exact hle x
  refine ⟨hi.integral_prod_left,?_⟩
  change (∫ ω, ∫ x, F ω x ∂volume ∂Q) ≤ _
  rw [integral_integral_swap hi,mass4,← integral_const_mul]
  exact integral_mono hi.integral_prod_right (wt4_int.const_mul B) hle

end
end ConformalPhi4.Limit
