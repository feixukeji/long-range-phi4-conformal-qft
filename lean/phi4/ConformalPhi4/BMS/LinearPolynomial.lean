import ConformalPhi4.BMS.LinearGain
import ConformalPhi4.WardHomogeneous

/-! 普通幂抽取在常数场和质心坐标场上的读数。 -/
open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Order.Linear
open Flow Flow.FC Tiling Classical Spatial Projection
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {σ n : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}
local notation "V" => Field σ hσ X
local notation "o" => Spatial.one σ hσ X

def cell (a : Fin 6 → ℂ) (x : X) (φ : V) (y : E3) :=
  extractionPolynomial a (fieldTrace φ x (zeroIndex 2) y)
    (fun i => fieldTrace φ x (first i) y)

def poly (a : Fin 6 → ℂ) (φ : V) := ∑ x : X, ∫ y in cb x.val, cell a x φ y

def quad (a : Fin 6 → ℂ) (x : X) (φ : V) (y : E3) :=
  let t : ℂ := fieldTrace φ x (zeroIndex 2) y
  a 1 * t^2 + ∑ i : Fin 3, a (i.castAdd 3 + 2) * t * (fieldTrace φ x (first i) y : ℂ)

def fourth (a : Fin 6 → ℂ) (x : X) (φ : V) (y : E3) :=
  a 0 * (fieldTrace φ x (zeroIndex 2) y : ℂ)^4

def b₂ (a : Fin 6 → ℂ) (φ : V) := ∑ x : X, ∫ y in cb x.val, quad a x φ y
def b₄ (a : Fin 6 → ℂ) (φ : V) := ∑ x : X, ∫ y in cb x.val, fourth a x φ y

lemma quad_int (a : Fin 6 → ℂ) (x : X) (φ : V) :
    IntegrableOn (quad a x φ) (cb x.val) := by
  apply IntegrableOn.mono_set _ cb_sub_cube
  apply ContinuousOn.integrableOn_compact (cube_compact _)
  have ht (i) := ((fieldHasTraces φ).1 x i).1
  unfold quad
  simp only [Fin.sum_univ_three]
  fun_prop

lemma fourth_int (a : Fin 6 → ℂ) (x : X) (φ : V) :
    IntegrableOn (fourth a x φ) (cb x.val) := by
  apply IntegrableOn.mono_set _ cb_sub_cube
  apply ContinuousOn.integrableOn_compact (cube_compact _)
  have ht := ((fieldHasTraces φ).1 x (zeroIndex 2)).1
  unfold fourth
  fun_prop

lemma cell_split (a : Fin 6 → ℂ) (x : X) (φ : V) (y : E3) :
    cell a x φ y = a 5 + quad a x φ y + fourth a x φ y := by
  simp only [cell,extractionPolynomial,quad,fourth]
  abel

lemma cell_int (a : Fin 6 → ℂ) (x : X) (φ : V) :
    IntegrableOn (cell a x φ) (cb x.val) := by
  simp_rw [show cell a x φ = _ from funext (cell_split a x φ)]
  exact ((integrable_const _).add (quad_int a x φ)).add (fourth_int a x φ)

lemma poly_ray (a : Fin 6 → ℂ) (φ : V) (t : ℝ) :
    poly a (t • φ) = X.card * a 5 + t^2 • b₂ a φ + t^4 • b₄ a φ := by
  have he (x : X) : (∫ y in cb x.val, cell a x (t • φ) y) =
      a 5 + t^2 • (∫ y in cb x.val, quad a x φ y) + t^4 • (∫ y in cb x.val, fourth a x φ y) := by
    have hq : IntegrableOn (fun y => t^2 • quad a x φ y) (cb x.val) := by
      simp only [Complex.real_smul]; exact (quad_int a x φ).const_mul _
    have hf : IntegrableOn (fun y => t^4 • fourth a x φ y) (cb x.val) := by
      simp only [Complex.real_smul]; exact (fourth_int a x φ).const_mul _
    refine Eq.trans (b := ∫ y in cb x.val, a 5 + t^2 • quad a x φ y + t^4 • fourth a x φ y) ?_ ?_
    · refine setIntegral_congr_fun (cb_meas _) fun y hy => ?_
      simp only [cell_split,quad,fourth,Fin.sum_univ_three,trace_scale t φ x _ (cb_sub_cube hy),
        Complex.real_smul,Complex.ofReal_pow,Complex.ofReal_mul]
      ring
    · have hi : IntegrableOn (fun y => a 5 + t^2 • quad a x φ y) (cb x.val) :=
        (integrable_const (a 5)).add hq
      rw [integral_add hi hf,integral_add (integrable_const _) hq,
        integral_smul,integral_smul,integral_const]
      simp
  simp only [poly,he,sum_add_distrib,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,
    b₂,b₄,smul_sum]

lemma poly_zero (a : Fin 6 → ℂ) : poly a (0 : V) = X.card * a 5 := by
  simpa using poly_ray a (0 : V) 0

lemma poly_even (a : Fin 6 → ℂ) (φ : V) : poly a (-φ) = poly a φ := by
  have h := poly_ray a φ (-1)
  have h' := poly_ray a φ 1
  norm_num at h h'
  exact h.trans h'.symm

def wick (g m : ℂ) (b : ℝ) : Fin 6 → ℂ :=
  ![g,m - 6*g*b,0,0,0,3*g*(b:ℂ)^2-m*b]

lemma wick_cross (g m : ℂ) (b : ℝ) (i : Fin 3) : wick g m b (i.castAdd 3 + 2) = 0 := by
  fin_cases i <;> rfl

lemma wick_eq (g m : ℂ) (b : ℝ) :
    potential (hσ := hσ) (X := X) Set.univ g m b = poly (wick g m b) := by
  funext φ
  unfold potential poly
  refine sum_congr rfl fun x _ => ?_
  rw [Set.univ_inter]
  refine setIntegral_congr_fun (cb_meas _) fun y _ => ?_
  simp only [cell,extractionPolynomial,wick_cross,zero_mul,sum_const_zero,wick4,wick2,
    show wick g m b 0 = g from rfl,show wick g m b 1 = m - 6*g*b from rfl,
    show wick g m b 5 = 3*g*(b:ℂ)^2-m*b from rfl]
  norm_num
  ring

lemma one_eval (x : X) {y : E3} (hy : y ∈ cube x.val.pos) :
    fieldTrace o x (zeroIndex 2) y = 1 ∧ ∀ i, fieldTrace o x (first i) y = 0 := by
  simp only [Spatial.one,trace_restrictSmooth _ _ _ hy,show (zeroIndex 2).val = 0 from rfl,
    pa_zero,cst_apply,first,pa_single,pd_cst]
  exact ⟨trivial,fun _ => rfl⟩

lemma one_values (a : Fin 6 → ℂ) :
    b₂ a o = X.card * a 1 ∧ b₄ a o = X.card * a 0 := by
  have h₂ (x : X) : (∫ y in cb x.val, quad a x o y) = a 1 := by
    refine Eq.trans (b := ∫ _y in cb x.val, a 1) ?_ (by simp)
    refine setIntegral_congr_fun (cb_meas _) fun y hy => ?_
    obtain ⟨hv,hg⟩ := one_eval (hσ := hσ) x (cb_sub_cube hy)
    simp [quad,hv,hg]
  have h₄ (x : X) : (∫ y in cb x.val, fourth a x o y) = a 0 := by
    refine Eq.trans (b := ∫ _y in cb x.val, a 0) ?_ (by simp)
    refine setIntegral_congr_fun (cb_meas _) fun y hy => ?_
    simp [fourth,(one_eval (hσ := hσ) x (cb_sub_cube hy)).1]
  simp [b₂,b₄,h₂,h₄]

private lemma coord_int (x : Blk) (i : Fin 3) :
    IntegrableOn (fun y : E3 => y i) (cb x) :=
  ((continuous_apply i).continuousOn.integrableOn_compact (cube_compact _)).mono_set cb_sub_cube

private lemma coord (x : Blk) (i : Fin 3) :
    (∫ y in cb x, y i) = (x.pos i:ℝ) := by
  let c : E3 := fun j => 2 * x.pos j
  have he : (fun y => c-y) ⁻¹' cubeInterior x = cubeInterior x := by
    ext y
    simp only [Set.mem_preimage,cubeInterior,Set.mem_pi,Set.mem_univ,true_implies,
      Set.mem_Ioo,Pi.sub_apply,c]
    refine forall_congr' fun j => ?_
    constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith
  have hp : MeasurePreserving (fun y => c-y) (volume.restrict (cb x)) (volume.restrict (cb x)) := by
    rw [← restrict_cubeInterior]
    have h := ((volume : Measure E3).measurePreserving_sub_left c).restrict_preimage
      (cubeInterior_open x).measurableSet
    rw [he] at h
    exact h
  have hv := hp.integral_comp (Homeomorph.subLeft c).toMeasurableEquiv.measurableEmbedding
    (fun y : E3 => y i)
  change (∫ y in cb x, c i - y i) = ∫ y in cb x, y i at hv
  rw [integral_sub (integrable_const _) (coord_int x i)] at hv
  simp [c] at hv
  linarith

lemma centered (hX : X.Nonempty) (i : Fin 3) :
    (∑ x : X, ∫ y in cb x.val, ((y i - bar X i : ℝ) : ℂ)) = 0 := by
  have he (x : X) : (∫ y in cb x.val, ((y i - bar X i : ℝ) : ℂ)) =
      (((x.val.pos i:ℝ) - bar X i : ℝ) : ℂ) := by
    rw [integral_complex_ofReal,integral_sub (coord_int _ _) (integrable_const _),coord]
    simp
  simp only [he,← Complex.ofReal_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  rw [sum_coe_sort X (fun x => (x.pos i:ℝ)),bar,mul_div_cancel₀ _ (by
    exact_mod_cast (card_pos.mpr hX).ne'),sub_self,Complex.ofReal_zero]

lemma b₂_cross (hX : X.Nonempty) (a : Fin 6 → ℂ) (i : Fin 3) :
    let u := axis σ hσ X (bar X) i
    b₂ a (o+u) - b₂ a o - b₂ a u = X.card * a (i.castAdd 3 + 2) := by
  intro u
  have hc (x : X) : IntegrableOn (fun y => ((y i - bar X i:ℝ):ℂ)) (cb x.val) :=
    ((coord_int x.val i).sub (integrable_const _)).ofReal
  have he (x : X) : (∫ y in cb x.val, quad a x (o+u) y) -
      (∫ y in cb x.val, quad a x o y) - (∫ y in cb x.val, quad a x u y) =
      2*a 1*(∫ y in cb x.val, ((y i - bar X i:ℝ):ℂ)) + a (i.castAdd 3 + 2) := by
    have hi : IntegrableOn (fun y => quad a x (o+u) y - quad a x o y) (cb x.val) :=
      (quad_int ..).sub (quad_int ..)
    rw [← integral_sub (quad_int ..) (quad_int ..),← integral_sub hi (quad_int ..)]
    refine Eq.trans (b := ∫ y in cb x.val, 2*a 1*((y i - bar X i:ℝ):ℂ) + a (i.castAdd 3 + 2)) ?_ ?_
    · refine setIntegral_congr_fun (cb_meas _) fun y hy => ?_
      have hym := cb_sub_cube hy
      obtain ⟨hv,hg⟩ := one_eval (hσ := hσ) x hym
      have ht : fieldTrace u x (zeroIndex 2) y = y i - bar X i := by
        unfold u axis
        rw [trace_restrictSmooth _ _ _ hym,show (zeroIndex 2).val = 0 from rfl,pa_zero,crdF_apply]
      have ht' (j) : fieldTrace u x (first j) y = if j = i then 1 else 0 := by
        unfold u axis
        rw [trace_restrictSmooth _ _ _ hym,first,pa_single,pd_crd,cst_apply]
      simp only [quad,trace_sum o u x _ hym,hv,hg,ht,ht',zero_add,
        Complex.ofReal_zero,mul_zero,sum_const_zero,Complex.ofReal_one,Complex.ofReal_add,
        apply_ite Complex.ofReal,mul_ite,mul_one,sum_ite_eq',mem_univ,if_true]
      ring
    · rw [integral_add ((hc x).const_mul _) (integrable_const _),integral_const_mul]
      simp
  unfold b₂
  rw [← sum_sub_distrib,← sum_sub_distrib]
  simp only [he,sum_add_distrib,← mul_sum,centered hX,mul_zero,zero_add,sum_const,card_univ,
    Fintype.card_coe,nsmul_eq_mul]

end
end ConformalPhi4.BMS.Order.Linear
