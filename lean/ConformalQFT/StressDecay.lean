import ConformalQFT.StressDefinitions

/-! The second gap forces the parity average of a scalar-pair response
to be invariant under every proper cubic rotation. We use four point states
at a time and do not need a state-operator correspondence. -/
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace ConformalQFT.Stress
open ConformalPhi4 Radial
noncomputable section
set_option maxHeartbeats 1800000

variable {S : Moments} {Δ : ℝ} {T : Mixed} {C : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : Tuple → H} {D : ℝ → H →L[ℂ] H}
    {R : (R3 ≃ₗᵢ[ℝ] R3) → H ≃ₗᵢ[ℂ] H} {F : H ≃ₗᵢ[ℂ] H}
    {n : ℕ}

def response (T : Mixed) (Δ : ℝ) (p : Fin n → Tuple) (a : Fin n → ℝ) (i j : Fin 3) :=
  ∑ k, a k * reflected Δ T (p k) i j

def vector (V : Tuple → H) (p : Fin n → Tuple) (a : Fin n → ℝ) :=
  ∑ k, a k • V (p k)

lemma square (h : Realizes Δ S V D R F) (p : Fin n → Tuple) (a : Fin n → ℝ) :
    ‖vector V p a‖^2 = ∑ k, ∑ l, a k * a l * kernel Δ S (p k) (p l) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (vector V p a)).symm.trans ?_
  simp only [vector,sum_inner,inner_sum,inner_smul_left_eq_smul,inner_smul_right_eq_smul,
    Complex.real_smul,h.2.1,Complex.ofReal_sum,Complex.ofReal_mul,mul_assoc,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..

lemma response_scale (h : TensorLaw Δ T) {x : Tuple} (hx : x.n = 2)
    {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) (i j : Fin 3) :
    reflected Δ T (shrink x r hr) i j = r^(3-2*Δ) * reflected Δ T x i j := by
  obtain ⟨n,x,hx',hi⟩ := x
  change n = 2 at hx
  subst n
  have hs : separated (J (x 0)) (J (x 1)) :=
    ⟨J_ne_zero (norm_pos_iff.mp (hi _).1),J_ne_zero (norm_pos_iff.mp (hi _).1),
      fun he => zero_ne_one (hx' (J_injective he))⟩
  have hT := (h _ _ hs).2.2.1 _ (inv_pos.mpr hr.1) i j
  change (∏ k : Fin 2, ‖r • x k‖^(-2*Δ)) * T (J (r • x 0)) (J (r • x 1)) i j =
    r^(3-2*Δ) * ((∏ k : Fin 2, ‖x k‖^(-2*Δ)) * T (J (x 0)) (J (x 1)) i j)
  simp only [Fin.prod_univ_two,J_smul,hT,norm_smul_of_nonneg hr.1.le]
  rw [Real.mul_rpow hr.1.le (norm_nonneg _),Real.mul_rpow hr.1.le (norm_nonneg _),
    Real.inv_rpow hr.1.le,← Real.rpow_neg hr.1.le]
  have he : r^(3-2*Δ) = r^(-2*Δ)*r^(-2*Δ)*r^(-(-3-2*Δ)) := by
    rw [← Real.rpow_add hr.1,← Real.rpow_add hr.1]
    congr 1; ring
  rw [he]
  ring

lemma scale_vector (h : Realizes Δ S V D R F) {p : Fin n → Tuple} (hp : ∀ k, (p k).n = 2)
    (a : Fin n → ℝ) (t : ℝ) (ht : 0 ≤ t) (hr : Real.exp (-t) ∈ Ioc (0:ℝ) 1) :
    D t (vector V p a) = Real.exp (-t*Δ*2) •
      vector V (fun k => shrink (p k) _ hr) a := by
  rw [vector,map_sum,vector,Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(D t).map_smul_of_tower,(h.2.2.2.2.2.1 _ ht).2.2 _ hr,hp,Nat.cast_ofNat,smul_comm]

theorem vanish (h : Realizes Δ S V D R F)
    (hT : TensorLaw Δ T) (hP : PositiveMixed Δ S T)
    (p : Fin n → Tuple) (hp : ∀ k, (p k).n = 2) (a : Fin n → ℝ) (i j : Fin 3)
    {γ : ℝ} (hg : 3 < γ)
    (hgap : ∀ t ≥ 0, ‖D t (vector V p a)‖ ≤ Real.exp (-t*γ) * ‖vector V p a‖) :
    response T Δ p a i j = 0 := by
  obtain ⟨B,hB,hb⟩ := hP
  have bound (t : ℝ) (ht : 0 ≤ t) :
      (response T Δ p a i j)^2 ≤
        B * (Real.exp (-(t*(γ-3))) * ‖vector V p a‖)^2 := by
    have hr : Real.exp (-t) ∈ Ioc (0:ℝ) 1 :=
      ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩
    let q := fun k => shrink (p k) _ hr
    have hq : ∀ k, (q k).n = 2 := hp
    have hv := hb n q hq a i j
    rw [← square h] at hv
    have hrsp : response T Δ q a i j =
        Real.exp (-t*(3-2*Δ)) * response T Δ p a i j := by
      unfold response q
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by
        rw [response_scale hT (hp k),Real.exp_mul]; ring
    change (response T Δ q a i j)^2 ≤ _ at hv
    rw [hrsp] at hv
    have hx := hgap t ht
    rw [scale_vector h hp a t ht hr,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le] at hx
    have hy := (show ‖vector V q a‖ ≤ Real.exp (-t*γ) * ‖vector V p a‖ /
        Real.exp (-t*Δ*2) from (le_div_iff₀' (Real.exp_pos _)).mpr hx)
    refine (mul_le_mul_iff_right₀ (sq_pos_of_pos (Real.exp_pos (-t*(3-2*Δ))))).mp ?_
    rw [← mul_pow]
    refine hv.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) hB).trans_eq ?_)
    rw [mul_div_right_comm,← Real.exp_sub,
      show -t*γ - -t*Δ*2 = -t*(3-2*Δ) + -(t*(γ-3)) by ring,Real.exp_add]
    ring
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.atTop_mul_const (sub_pos.mpr hg))
  have hu := ge_of_tendsto (((ht.mul_const ‖vector V p a‖).pow 2).const_mul B)
    ((eventually_ge_atTop 0).mono bound)
  simp only [zero_mul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero] at hu
  exact sq_eq_zero_iff.mp (le_antisymm hu (sq_nonneg _))

def negation : R3 ≃ₗᵢ[ℝ] R3 := LinearIsometryEquiv.neg ℝ

lemma rotate_neg (x : Tuple) (A : R3 ≃ₗᵢ[ℝ] R3) :
    rotate A (rotate negation x) = rotate negation (rotate A x) := by
  unfold rotate
  congr 1
  funext i
  exact map_neg A _

lemma neg_neg_tuple (x : Tuple) : rotate negation (rotate negation x) = x := by
  cases x
  unfold rotate
  congr 1
  funext i
  exact neg_neg _

theorem difference_anisotropic (h : Realizes Δ S V D R F) (p : Tuple) (hp : p.n = 2)
    (A : R3 ≃ₗᵢ[ℝ] R3) (hA : octahedral A) :
    anisotropic R F (V p + V (rotate negation p) -
      (V (rotate A p) + V (rotate negation (rotate A p)))) := by
  have hf := h.2.2.1
  have hr := h.2.2.2.1
  have hn (x : Tuple) : (rotate negation x).n = x.n := rfl
  have ha : (rotate A p).n = p.n := rfl
  refine ⟨?_,?_,?_⟩
  · simp only [map_sub,map_add,hf,hn,ha,hp,even_two.neg_one_pow,one_smul]
  · change R negation _ = _
    simp only [map_sub,map_add,hr,neg_neg_tuple]
    abel
  intro w hw
  have he (q : Tuple) : ⟪w,V (rotate A q)⟫_ℂ = ⟪w,V q⟫_ℂ := by
    rw [← hr,← (R A).inner_map_map w (V q),hw A hA]
  rw [← rotate_neg p A,inner_sub_right,inner_add_right,inner_add_right,he,he,sub_self]

theorem invariant_sum (hS : Spectrum Δ S) (hT : TensorLaw Δ T) (hP : PositiveMixed Δ S T)
    (p : Tuple) (hp : p.n = 2) (A : R3 ≃ₗᵢ[ℝ] R3) (hA : octahedral A) (i j : Fin 3) :
    reflected Δ T p i j + reflected Δ T (rotate negation p) i j =
    reflected Δ T (rotate A p) i j + reflected Δ T (rotate negation (rotate A p)) i j := by
  obtain ⟨hg,H,h₁,h₂,h₃,V,D,R,F,h,hgap⟩ := hS
  let q : Fin 4 → Tuple := ![p,rotate negation p,rotate A p,rotate negation (rotate A p)]
  let a : Fin 4 → ℝ := ![1,1,-1,-1]
  have hq : ∀ k, (q k).n = 2 := by intro k; fin_cases k <;> exact hp
  have hv : anisotropic R F (vector V q a) := by
    convert difference_anisotropic h p hp A hA using 1
    simp [vector,q,a,Fin.sum_univ_four]
    abel
  have hh := vanish h hT hP q hq a i j hg (fun t ht => (hgap t ht _).2 hv)
  simp [response,a,q,Fin.sum_univ_four] at hh
  linarith

end
end ConformalQFT.Stress
