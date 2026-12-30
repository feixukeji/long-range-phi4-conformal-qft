import ConformalQFT.WightmanJacobian

/-! Transport of the real product density. The absolute Jacobian
combines with the pushforward of the individual test functions to
give precisely the holomorphic multiplier on the real slice. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
namespace ConformalQFT.Spacetime.Projective
open Wick
noncomputable section
set_option maxHeartbeats 1250000
attribute [local instance] sites_haar
variable {n : ℕ} {A : Motion} {Δ : ℝ} {x : Sites n} {f g : Tests n} {K : Set (Sites n)}

def supports (f : Tests n) := {x : Sites n | ∀ i, x i ∈ tsupport (f i)}

lemma supports_closed (f : Tests n) : IsClosed (supports f) := by
  simp only [supports,Set.ofPred_forall]
  exact isClosed_iInter fun i => (isClosed_tsupport _).preimage (continuous_apply i)

lemma tensor_support (f : Tests n) : tsupport (tensor f) ⊆ supports f := by
  refine closure_minimal (fun x hx i => ?_) (supports_closed f)
  change tensor f x ≠ 0 at hx
  rw [tensor_apply] at hx
  exact subset_tsupport _ (Complex.ofReal_ne_zero.mp
    (Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ i)))

lemma supports_image (hg : ∀ i, transforms Δ A.val (f i) (g i)) :
    supports g ⊆ push A '' supports f := by
  intro y hy
  choose x hx he using fun i => (hg i).2.1 (hy i)
  exact ⟨x,hx,funext he⟩

def slope (A : Motion) (x : Sites n) : Sites n →L[ℝ] Sites n :=
  ContinuousLinearMap.pi fun i =>
    (fderiv ℝ (chart A.val) (x i)).comp (ContinuousLinearMap.proj (φ := fun _ : Fin n => R3) i)

lemma push_deriv (h : ∀ i, 0 < denominator A.val (x i)) :
    HasFDerivAt (push A) (slope A x) x :=
  hasFDerivAt_pi.mpr fun i => ((smooth_chart (h i).ne').differentiableAt (by simp)).hasFDerivAt.comp
    x (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => R3) i).hasFDerivAt

lemma slope_factor (h : ∀ i, 0 < denominator A.val (x i))
    (hg : ∀ i, transforms Δ A.val (f i) (g i)) :
    ((|(slope A x).det| : ℝ) : ℂ) * tensor g (push A x) =
      tensor f x * multiplier Δ (extend A) (realSites x) := by
  have h₁ : (slope A x).det = ∏ i, (fderiv ℝ (chart A.val) (x i)).det :=
    ContinuousLinearMap.det_pi _
  rw [h₁,Finset.abs_prod,Complex.ofReal_prod,tensor_apply,tensor_apply,multiplier,
    ← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have he : ((denominator A.val (x i))^3)⁻¹ * denominator A.val (x i)^(3-Δ) =
      denominator A.val (x i)^(-Δ) := by
    rw [Real.rpow_sub (h i),Real.rpow_ofNat,div_eq_mul_inv,← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ (h i).ne'),one_mul,Real.rpow_neg (h i).le]
  rw [chart_det (h i),push,Function.comp_apply,(hg i).density_eq,density_forward (h i),
    realSites,Function.comp_apply,real_denom,factor_real
      (Complex.conj_ofReal (denominator A.val (x i))) (h i),
    Complex.ofReal_re,← Complex.ofReal_mul,← Complex.ofReal_mul,← mul_assoc,he,mul_comm]

lemma push_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (G : Sites n → E) (hK : IsCompact K) (hf : supports f ⊆ K)
    (h : ∀ x ∈ K, ∀ i, 0 < denominator A.val (x i))
    (hg : ∀ i, transforms Δ A.val (f i) (g i)) :
    (∫ y, tensor g y • G y) =
      ∫ x, tensor f x • multiplier Δ (extend A) (realSites x) • G (push A x) := by
  have hi : InjOn (push A) K := fun x hx y hy he =>
    funext fun i => chart_inj (h x hx i).ne' (h y hy i).ne' (congrFun he i)
  have hd (x) (hx : x ∈ K) : HasFDerivWithinAt (push A) (slope A x) K x :=
    (push_deriv (h _ hx)).hasFDerivWithinAt
  have hm : tsupport (tensor g) ⊆ push A '' K :=
    (tensor_support g).trans ((supports_image hg).trans (image_mono hf))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := push A '' K)
      (fun y hy => by simp [image_eq_zero_of_notMem_tsupport (mt (@hm y) hy)]),
    integral_image_eq_integral_abs_det_fderiv_smul volume hK.measurableSet hd hi,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
      (f := fun x => tensor f x • multiplier Δ (extend A) (realSites x) • G (push A x))
      (fun x hx => by
        have h' : x ∉ tsupport (tensor f) := fun h' => hx (hf (tensor_support f h'))
        simp [image_eq_zero_of_notMem_tsupport h'])]
  refine setIntegral_congr_fun hK.measurableSet fun x hx => ?_
  rw [← Complex.coe_smul,smul_smul,slope_factor (h _ hx) hg,smul_smul]

lemma tuples_of_relation {R : Test → Test → Prop} {u v : List Test}
    (h : List.Forall₂ R u v) : ∃ f g : Tests u.length,
      u = List.ofFn f ∧ v = List.ofFn g ∧ ∀ i, R (f i) (g i) := by
  induction h with
  | nil => exact ⟨Fin.elim0,Fin.elim0,by simp,by simp,fun i => Fin.elim0 i⟩
  | @cons a b u v h₁ _ ih =>
    obtain ⟨f,g,hf,hg,hr⟩ := ih
    refine ⟨Fin.cons a f,Fin.cons b g,?_,?_,?_⟩
    · simp only [List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,← hf]
    · simp only [List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,← hg]
    intro i
    cases i using Fin.cases with
    | zero => exact h₁
    | succ i => simpa using hr i

end
end ConformalQFT.Spacetime.Projective
