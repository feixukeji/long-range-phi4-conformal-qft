import ConformalPhi4.Limit.Density
import ConformalPhi4.Point.Convergence
import Mathlib.MeasureTheory.Integral.Pi

/-! 真正的有限环面点关联。任意阶乘积与期望交换，
此处的可积性只用固定截断的高斯矩，不要求关于周期的一致常数。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Point
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Limit Volume
open Ward1 (UM)
set_option maxHeartbeats 1300000
variable {n L k m q : ℕ} {Δ g μ : ℝ} {D : DCutoff} {γ : Measure Sm} {ν : Law}

def fields (Δ Λ : ℝ) (x : Fin n → R3) (φ : Sm) :=
  ∏ i, Λ^Δ * eval φ (Λ • x i)

def torus (D : DCutoff) (Δ g μ : ℝ) (L k m q : ℕ) (γ : Measure Sm)
    (x : Fin n → R3) : ℝ :=
  avg γ (weightAt D Δ g μ L k m 0 q) (fields Δ ((L:ℝ)^k) x)

lemma fields_meas (n : ℕ) (Δ Λ : ℝ) :
    Measurable (Function.uncurry (fields (n := n) Δ Λ)) := by
  change Measurable (fun p : (Fin n → R3) × Sm => ∏ i, Λ^Δ * eval p.2 (Λ • p.1 i))
  refine Finset.measurable_prod _ fun i _ => ?_
  exact (eval_joint.comp (measurable_snd.prodMk (((measurable_pi_apply i).comp
    measurable_fst).const_smul Λ))).const_mul _

lemma torus_meas [IsProbabilityMeasure γ] (n : ℕ) (D : DCutoff) (Δ g μ : ℝ) (L k m q : ℕ)
    : Measurable (torus (n := n) D Δ g μ L k m q γ) := by
  have hw : Measurable (weightAt D Δ g μ L k m 0 q) := by
    rw [funext (weightAt_zero D Δ g μ L k m q)]
    exact (D.measurable_V ..).neg.exp
  exact ((hw.comp measurable_snd).mul (fields_meas n Δ ((L:ℝ)^k))
    ).stronglyMeasurable.integral_prod_right' (ν := γ) |>.measurable.div_const _

private lemma fields_bound [IsProbabilityMeasure γ] {w : Sm → ℝ}
    (hw : UM γ (fun φ _ => w φ)) (hy : UM γ (fun φ x => (φ:E3 → ℝ) x))
    (n : ℕ) (Δ Λ : ℝ) :
    ∃ B : ℝ, ∀ x : Fin n → R3,
      Integrable (fun φ => w φ * fields Δ Λ x φ) γ ∧
      (∫ φ, ‖w φ * fields Δ Λ x φ‖ ∂γ) ≤ B := by
  let Y := fun (φ : Sm) (x : E3) => Λ^Δ * (φ:E3 → ℝ) x
  have hu : UM γ Y := hy.const_mul _
  have hh := hw.mul (hu.pow n)
  obtain ⟨C,hC⟩ := hh.mom 1
  let X := fun (x : E3) (φ : Sm) => ‖w φ * Y φ x ^ n‖
  have hi (x) : Integrable (X x) γ := (hh.integrable x).norm
  have hb (x) : (∫ φ, X x φ ∂γ) ≤ (C:ℝ) := by
    have h := hC x
    rw [show (∫ φ, X x φ ∂γ) = (∫⁻ φ, ‖w φ * Y φ x ^ n‖ₑ ∂γ).toReal from
      integral_norm_eq_lintegral_enorm (hh.integrable x).aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.coe_ne_top (by simpa only [pow_one] using h)).trans_eq
      (ENNReal.coe_toReal C)
  refine ⟨(∫ φ, ‖w φ‖ ∂γ) + ∑ _i : Fin n, (C:ℝ),fun x => ?_⟩
  let y := fun i => barePoint Λ (x i)
  let G := fun φ => ‖w φ‖ + ∑ i, X (y i) φ
  have hw' : Integrable w γ := hw.integrable 0
  have hsum := integrable_finsetSum univ fun i _ => hi (y i)
  have hG : Integrable G γ := hw'.norm.add hsum
  have hle (φ) : ‖w φ * fields Δ Λ x φ‖ ≤ G φ := by
    rcases isEmpty_or_nonempty (Fin n) with h|h
    · simp [fields,G]
    obtain ⟨j,_,hj⟩ := univ.exists_max_image (fun i => ‖Y φ (y i)‖) univ_nonempty
    refine le_trans ?_ (le_add_of_nonneg_left (norm_nonneg (w φ)))
    refine le_trans ?_ (single_le_sum (f := fun i => X (y i) φ)
      (fun _ _ => norm_nonneg _) (mem_univ j))
    change ‖w φ * ∏ i, Y φ (y i)‖ ≤ ‖w φ * Y φ (y j) ^ n‖
    rw [norm_mul,norm_mul,norm_pow,Real.norm_eq_abs (∏ _, _),Finset.abs_prod]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    simpa using prod_le_prod (s := univ) (f := fun i => |Y φ (y i)|)
      (g := fun _ => ‖Y φ (y j)‖) (fun _ _ => abs_nonneg _) hj
  have hm : Measurable (fun φ => w φ * fields Δ Λ x φ) :=
    (hw.meas_at 0).mul ((fields_meas n Δ Λ).comp (measurable_const.prodMk measurable_id))
  have hI := hG.mono' hm.aestronglyMeasurable (ae_of_all _ hle)
  refine ⟨hI,(integral_mono hI.norm hG hle).trans ?_⟩
  unfold G
  rw [integral_add hw'.norm hsum,integral_finsetSum _ fun i _ => hi (y i)]
  exact add_le_add le_rfl (sum_le_sum fun _ _ => hb _)

theorem torus_moment (hL : 1 ≤ L) (hd : 1 ≤ 2*Δ) (hg : 0 < g)
    (law : D.Gaussian Δ L (k+m) q γ) (h : D.IsCut Δ g μ L k m q ν) (f : Fin n → Test) :
    (∫ φ, ∏ i, φ (f i) ∂ν) =
      ∫ x, (∏ i, f i (x i)) * torus D Δ g μ L k m q γ x := by
  let Λ := (L:ℝ)^k
  let V := fun φ => -D.V Δ g μ (side L (k+m) q) φ
  let W := weightAt D Δ g μ L k m 0 q
  have := law.1
  obtain ⟨_,_,hG⟩ := gaussian_GF hL hd law
  have hw : UM γ (fun φ _ => W φ) := weight_um (γ := fun _ => γ) (q := q) (n := k) (m := m) hL hg law hG HasCompactSupport.zero μ
  obtain ⟨B,hb⟩ := fields_bound hw hG.um n Δ Λ
  have hm : Measurable (fun x : Fin n → R3 => ∏ i, f i (x i)) :=
    Finset.measurable_prod _ fun i _ => (f i).continuous.measurable.comp (measurable_pi_apply i)
  have hi : Integrable (fun x : Fin n → R3 => ∏ i, f i (x i)) :=
    Integrable.fintype_prod (μ := fun _ => volume) (f := fun i => ⇑(f i))
      fun i => (f i).integrable
  refine Eq.trans ?_ (avg_spatial (fields_meas n Δ Λ) (hw.meas_at 0) hm hi
    (fun x => (hb x).1) (fun x => (hb x).2))
  obtain ⟨γ',T,hγ,hT,he,_,_,hv⟩ := h
  have ee := hγ.unique law
  subst γ'
  have hmf : Measurable (fun φ : Field R3 => ∏ i, φ (f i)) :=
    Finset.measurable_prod _ fun i _ => (FieldBorel.cont_ev (f i)).measurable
  let Y := fun φ => ∫ x, (∏ i, f i (x i)) * fields Δ Λ x φ
  have he' : (fun φ => ∏ i, T φ (f i)) =ᵐ[γ.tilted V] Y := by
    filter_upwards [(tilted_absolutelyContinuous γ V).ae_le he] with φ hφ
    unfold Y
    simp_rw [hφ]
    rw [← integral_fin_nat_prod_volume_eq_prod
      (fun i x => Λ^Δ * eval φ (Λ • x) * f i x)]
    exact integral_congr_ae (ae_of_all _ fun x => by
      simp only [fields,prod_mul_distrib]; ring)
  rw [hv,integral_map hT.aemeasurable hmf.aestronglyMeasurable,integral_congr_ae he',
    integral_tilted]
  simp only [V,smul_eq_mul,div_mul_eq_mul_div,integral_div,avg,W,weightAt_zero,Y]

end
end ConformalPhi4.Point
