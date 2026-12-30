import ConformalPhi4.WardEvenOrigin
import ConformalPhi4.BMS.LinearPart

/-! 小集跨越粗块边界时，在两个父块的交点接合一阶 Taylor 式。
仿射余项的估计不要求某个细块位于父块中心。 -/
open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Order.Linear
open Flow Flow.FC Tiling Classical Spatial Projection ConformalPhi4.Lattice
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {L n σ : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk} {z u : E3} {d : ℝ}

private theorem across (φ : Field σ hσ Z) (hv : directionNorm σ hσ Z φ ≤ 1)
    (y x : Z) (hy : u ∈ cube y.val.pos) (hx : z ∈ cube x.val.pos)
    (ht : ∀ k, |y.val.pos k - x.val.pos k| ≤ 1)
    {r : ℝ} (hr : ‖u-z‖ ≤ r) :
    |fieldTrace φ y (zeroIndex 2) u - fieldTrace φ x (zeroIndex 2) z -
      ∑ i, fieldTrace φ x (first i) z * (u i-z i)| ≤ 27*r^2 ∧
    ∀ i, |fieldTrace φ y (first i) u - fieldTrace φ x (first i) z| ≤ 6*r := by
  obtain ⟨w,hw,h₁,h₂⟩ := mid_pt ht hy hx
  have hr' := (norm_nonneg _).trans hr
  have gl (i) := (first_lip φ x i hw.2 hx).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hv (by norm_num)) (h₂.trans hr) (norm_nonneg _) (by norm_num))
  have gr (i) := (first_lip φ y i hy hw.1).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hv (by norm_num)) (h₁.trans hr) (norm_nonneg _) (by norm_num))
  have eq (a) := (fieldHasTraces φ).2 y x a w hw.1 hw.2
  constructor
  · have a := (value_taylor φ y hy hw.1).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hv (by norm_num))
      (pow_le_pow_left₀ (norm_nonneg _) (h₁.trans hr) 2) (by positivity) (by norm_num))
    have b := (value_taylor φ x hw.2 hx).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hv (by norm_num))
      (pow_le_pow_left₀ (norm_nonneg _) (h₂.trans hr) 2) (by positivity) (by norm_num))
    have c : |∑ i, (fieldTrace φ x (first i) w - fieldTrace φ x (first i) z) * (u i-w i)| ≤
        9*r^2 := by
      refine (Finset.abs_sum_le_sum_abs ..).trans (le_trans
        (b := ∑ _i : Fin 3, 3*1*r*r) (sum_le_sum fun i _ => ?_) ?_)
      · rw [abs_mul]
        exact mul_le_mul (gl i) ((norm_le_pi_norm (u-w) i).trans (h₁.trans hr))
          (abs_nonneg _) (by positivity)
      · simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; push_cast; exact le_of_eq (by ring)
    simp only [eq] at a
    refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans
      ((add_le_add ((abs_add_le _ _).trans (add_le_add a b)) c).trans_eq (by ring)))
    congr 1
    simp only [Fin.sum_univ_three]
    ring
  · intro i
    have a := gr i
    rw [eq] at a
    exact (abs_sub_le _ (fieldTrace φ x (first i) w) _).trans
      ((add_le_add a (gl i)).trans_eq (by ring))

private theorem affine_bound (x : X) (ho : Odd L) (hl : 180 ≤ L)
    (hx : IsPoly L 0 X) (h8 : X.card ≤ 8) (hu : ∀ l ∈ X, up (L := L) l ∈ Z)
    (hz : z ∈ cube x.val.pos) (d : ℝ) (v : Field σ hσ Z) (hv : directionNorm σ hσ Z v ≤ 1) :
    let ψ := shrinkField ho d hu v
    directionNorm σ hσ X (ψ - affine x hz ψ) ≤ (L:ℝ)^(-d) * (6075 * (L:ℝ)⁻¹^2) := by
  intro ψ
  let a := (L:ℝ)^(-d)
  let t := (L:ℝ)⁻¹
  have hp : (0:ℝ) < L := by exact_mod_cast ho.pos
  have ha : 0 < a := by unfold a; positivity
  have ht : 0 < t := by unfold t; positivity
  have hr : 0 ≤ a * (6075*t^2) := by positivity
  apply Seminorm.finset_sup_apply_le hr
  rintro ⟨y,i⟩ _
  apply (ContinuousMap.norm_le _ hr).mpr
  rintro ⟨u,h⟩
  change |fieldTrace (ψ - affine x hz ψ) y i u| ≤ _
  rw [trace_sub y _ _ _ h]
  have hn (k) : |(parent hu y).val.pos k - (parent hu x).val.pos k| ≤ 1 :=
    par_near (by omega : (0:ℤ) < L)
      ((small_near ho.pos hx.1 h8 hx.2 x.property y.property k).trans (by omega))
  obtain ⟨hval,hgrad⟩ := across v hv (parent hu y) (parent hu x)
    (shrink_cube ho y.val ⟨u,h,rfl⟩) (shrink_cube ho x.val ⟨z,hz,rfl⟩)
    hn (scaled_distance x ho hx h8 hz y h)
  rcases low_cases i with rfl|⟨j,rfl⟩|⟨j,k,rfl⟩
  · rw [affine_trace _ x hz y h]
    unfold ψ
    rw [shrink_value ho hu d v y h,shrink_value ho hu d v x hz]
    simp_rw [shrink_grad ho hu d v x hz]
    have hh := mul_le_mul_of_nonneg_left hval ha.le
    rw [← abs_of_nonneg ha.le,← abs_mul,abs_of_nonneg ha.le] at hh
    refine le_trans (le_of_eq ?_) (hh.trans_eq (by unfold a; ring))
    congr 1
    simp only [a,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_three]
    ring
  · rw [affine_grad _ x hz y h]
    unfold ψ
    rw [shrink_grad ho hu d v y h,shrink_grad ho hu d v x hz,← mul_sub,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (L:ℝ)^(-d)*(L:ℝ)⁻¹)]
    refine (mul_le_mul_of_nonneg_left (hgrad j) (by positivity)).trans ?_
    change a*t*(6*(t*15)) ≤ a*(6075*t^2)
    linarith only [show 0 ≤ a*t^2 by positivity]
  · rw [(second_trace _ x hz y h j k).2,sub_zero]
    exact (shrink_second_le ho hu d v hv y h j k).trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) (by norm_num)) ha.le)

private lemma recenter {f : Field σ hσ X → ℂ} (hf : flat (bar X) f) (z : E3) : flat z f := by
  refine ⟨hf.1,hf.2.1,fun i => ?_,hf.2.2.2⟩
  have h : axis σ hσ X z i = axis σ hσ X (bar X) i +
      (bar X i - z i) • Spatial.one σ hσ X := by
    unfold axis Spatial.one
    rw [← map_smul,← map_add]
    congr 1
    ext y
    change y i - z i = y i - bar X i + (bar X i - z i)*1
    ring
  rw [h,map_add,map_smul,hf.2.2.1,hf.2.1,smul_zero,add_zero]

def delta (L : ℕ) (d : ℝ) := 2 * evenRate L d

lemma delta_pos (ho : Odd L) (d : ℝ) : 0 < delta L d := by
  have := ho.pos
  unfold delta evenRate
  positivity

lemma sixth (ho : Odd L) (hd : 7/10 ≤ d) :
    ((L:ℝ)^(-d))^6 ≤ delta L d := by
  have he := (exponents (by exact_mod_cast ho.pos : (1:ℝ) ≤ L) hd).2.2
  exact he.trans (le_mul_of_one_le_left ((by positivity : 0 ≤ ((L:ℝ)^(-d))^6).trans he)
    one_le_two)

lemma origin (hn : 9 ≤ n) (ho : Odd L) (hl : 180 ≤ L)
    (hx : IsPoly L 0 X) (h8 : X.card ≤ 8) (hu : ∀ l ∈ X, up (L := L) l ∈ Z)
    (hd : 7/10 ≤ d) {f : Field σ hσ X → ℂ}
    (hf : ContDiff ℝ n f) (he : ∀ v, f (-v) = f v) (hz' : flat (bar X) f) (r : ℝ) :
    zeroFieldNorm n r (fun φ => f (shrinkField ho d hu φ)) ≤
      ENNReal.ofReal (delta L d) * zeroFieldNorm n r f := by
  let x : X := ⟨_,hx.1.1.choose_spec⟩
  have hz := ctr_mem x.val.pos
  let T : Field σ hσ Z →L[ℝ] Field σ hσ X := ⟨_,continuous_shrinkField ho hu d⟩
  let a := (L:ℝ)^(-d)
  let t := (L:ℝ)⁻¹
  have h1 : 1 ≤ (L:ℝ) := by exact_mod_cast ho.pos
  have hp := zero_lt_one.trans_le h1
  have ha : 0 < a := Real.rpow_pos_of_pos hp _
  have ha' : a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
  have ht : 0 < t := inv_pos.mpr hp
  have hc (v) (hv : directionNorm σ hσ Z v ≤ 1) : directionNorm σ hσ X (T v) ≤ a :=
    (direction_shrinkField ho hu d v).trans (mul_le_of_le_one_right ha.le hv)
  have hp' (v) (hv : directionNorm σ hσ Z v ≤ 1) :=
    (constant_le (T v) x hz).trans (hc v hv)
  have hl' (v) (hv : directionNorm σ hσ Z v ≤ 1) := point_gain x ho hl hx h8 hu hz d v hv
  have hr (v) (hv : directionNorm σ hσ Z v ≤ 1) := affine_bound x ho hl hx h8 hu hz d v hv
  obtain ⟨h₂,h₄,h₆⟩ := exponents h1 hd
  have hδ : 0 < a*(90*t) := by positivity
  have hρ : 0 < a*(6075*t^2) := by positivity
  have h₂' : a*(90*t)*(a*(90*t)) + a*(a*(6075*t^2)) + a*(6075*t^2)*a ≤ delta L d := by
    unfold delta
    change a*(90*t)*(a*(90*t)) + a*(a*(2025*t^2)) + a*(2025*t^2)*a ≤ evenRate L d at h₂
    linarith only [h₂,show 0 ≤ a^2*t^2 by positivity]
  have h₄' := h₄.trans (le_mul_of_one_le_left
    ((pow_nonneg ha.le _).trans h₆) one_le_two)
  have hf9 : ContDiff ℝ 9 f := hf.of_le (by exact_mod_cast hn)
  have hflat := recenter hz' (fun j => x.val.pos j)
  have gain (j : ℕ) : Gain (directionNorm σ hσ X) (directionNorm σ hσ Z) T f (delta L d) j := by
    by_cases hj : 6 ≤ j
    · exact high_gain ha ha' hc hj (sixth ho hd)
    exact even_gain hf9 he hz'.1 ha ha' hc (sixth ho hd)
      (second_gain ha hδ hρ hp' hl' hr (flat.pairs x hz hflat hf9) h₂')
      (fourth_gain ha hδ hc hp' hl' (flat.four x hz hflat) h₄') j (by omega)
  change fieldJet n r (f ∘ T) 0 ≤ _
  unfold zeroFieldNorm fieldJet
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [T.iteratedFDeriv_comp_right hf 0 (by exact_mod_cast hj'),map_zero,
    mul_left_comm (ENNReal.ofReal (delta L d))]
  exact mul_le_mul_of_nonneg_left (gain j).bound zero_le

end
end ConformalPhi4.BMS.Order.Linear
