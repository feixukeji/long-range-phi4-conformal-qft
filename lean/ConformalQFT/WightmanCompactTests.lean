import ConformalQFT.WightmanAffine

/-! Compact truncation of products in Schwartz topology. The cutoff
does not enlarge any individual support, so spacelike separation is
preserved during this approximation. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped SchwartzMap ContDiff
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1400000
variable {n : ℕ} {R : ℝ}

def cutBump : ContDiffBump (0:R3) := ⟨1,2,one_pos,one_lt_two⟩
def cutTest : Test := cutBump.hasCompactSupport.toSchwartzMap cutBump.contDiff

def restrictTest (R : ℝ) (f : Test) : Test := by
  classical
  exact if h : 1 ≤ R then
    let g : R3 ≃ₜ R3 := Homeomorph.smulOfNeZero R⁻¹
      (inv_ne_zero (zero_lt_one.trans_le h).ne')
    ((cutBump.hasCompactSupport.comp_homeomorph g).mul_right (f' := ⇑f)).toSchwartzMap
      (((cutTest.smooth ⊤).comp (contDiff_id.const_smul R⁻¹)).mul (f.smooth ⊤))
  else 0

lemma restrictTest_apply (h : 1 ≤ R) (f : Test) (x : R3) :
    restrictTest R f x = cutTest (R⁻¹ • x) * f x := by rw [restrictTest,dif_pos h]; rfl

lemma restrictTest_support (h : 1 ≤ R) (f : Test) :
    tsupport (restrictTest R f) ⊆ tsupport f := by
  refine closure_mono fun x hx he => hx ?_
  rw [restrictTest_apply h,show f x = 0 from he,mul_zero]

lemma restrictTest_compact (h : 1 ≤ R) (f : Test) : HasCompactSupport (restrictTest R f) := by
  let g : R3 ≃ₜ R3 := Homeomorph.smulOfNeZero R⁻¹ (inv_ne_zero (zero_lt_one.trans_le h).ne')
  have he : ⇑(restrictTest R f) = (⇑cutBump ∘ g)*⇑f := funext (restrictTest_apply h f)
  rw [he]
  exact (cutBump.hasCompactSupport.comp_homeomorph g).mul_right

lemma restrict_tensor (h : 1 ≤ R) (f : Tests n) (x : Sites n) :
    tensor (restrictTest R ∘ f) x =
      realTensor (fun _ : Fin n => cutTest) (R⁻¹ • x) • tensor f x := by
  rw [tensor_apply,tensor_apply,Complex.real_smul]
  simp only [Function.comp_apply,restrictTest_apply h,Complex.ofReal_mul,Finset.prod_mul_distrib,
    ← Complex.ofReal_prod,realTensor]
  rfl

lemma restrict_eq (h : 1 ≤ R) (f : Tests n) {x : Sites n} (hx : ‖x‖ < R) :
    tensor (restrictTest R ∘ f) x = tensor f x := by
  rw [restrict_tensor h]
  suffices realTensor (fun _ : Fin n => cutTest) (R⁻¹ • x) = 1 by rw [this,one_smul]
  have hp := zero_lt_one.trans_le h
  change (∏ i, cutBump (R⁻¹ • x i)) = 1
  refine Finset.prod_eq_one fun i _ => cutBump.one_of_mem_closedBall ?_
  change R⁻¹ • x i ∈ Metric.closedBall (0:R3) 1
  rw [mem_closedBall_zero_iff,norm_smul,norm_inv,Real.norm_of_nonneg hp.le,inv_mul_le_iff₀ hp,mul_one]
  exact (norm_le_pi_norm x i).trans hx.le

private lemma uniform_cut (f : Kernel n) (b : 𝓢(Sites n,ℝ)) (k l : ℕ) :
    ∃ C, ∀ R : ℝ, 1 ≤ R → ∀ x : Sites n, ‖x‖^k *
      ‖iteratedFDeriv ℝ l (fun y => b (R⁻¹ • y) • f y) x‖ ≤ C := by
  refine ⟨∑ i ∈ Finset.range (l+1), (l.choose i:ℝ) * SchwartzMap.seminorm ℝ 0 i b *
    SchwartzMap.seminorm ℂ k (l-i) f,fun R hr x => ?_⟩
  have hp := zero_lt_one.trans_le hr
  have h := norm_iteratedFDeriv_smul_le ((b.smooth l).comp (contDiff_id.const_smul R⁻¹))
    (f.smooth l) x (n := l) le_rfl
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ‖x‖^k)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hb : ‖iteratedFDeriv ℝ i (fun y => b (R⁻¹ • y)) x‖ ≤ SchwartzMap.seminorm ℝ 0 i b := by
    rw [iteratedFDeriv_comp_const_smul _ (b.smooth i),norm_smul,norm_pow,norm_inv,
      Real.norm_of_nonneg hp.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by positivity)
      (inv_le_one_of_one_le₀ hr))).trans (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ b i _)
  rw [mul_left_comm]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity))
    (SchwartzMap.le_seminorm ℂ k (l-i) f x) (by positivity)
      (mul_nonneg (by positivity) (apply_nonneg _ _))

lemma restrict_limit (f : Tests n) :
    Tendsto (fun R : ℝ => tensor (restrictTest R ∘ f)) atTop (𝓝 (tensor f)) := by
  rw [(schwartz_withSeminorms ℂ (Sites n) ℂ).tendsto_nhds]
  rintro ⟨k,l⟩ ε hε
  let b := realTensor (fun _ : Fin n => cutTest)
  obtain ⟨C,hC⟩ := uniform_cut (tensor f) b (k+1) l
  let M := C + SchwartzMap.seminorm ℂ (k+1) l (tensor f)
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_gt_atTop (M/(ε/2))] with R hR h
  let g := tensor (restrictTest R ∘ f)
  let u := g - tensor f
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℂ k l u (half_pos hε).le ?_)
    (half_lt_self hε)
  intro x
  by_cases hx : ‖x‖ < R
  · have h₀ : x ∉ tsupport u := by
      rw [tsupport,mem_closure_iff]
      intro he
      obtain ⟨y,hy,hy'⟩ := he (Metric.ball 0 R) Metric.isOpen_ball (mem_ball_zero_iff.mpr hx)
      exact hy' (sub_eq_zero.mpr (restrict_eq hR f (mem_ball_zero_iff.mp hy)))
    have h' : x ∉ tsupport (iteratedFDeriv ℝ l u) := fun h => h₀ (tsupport_iteratedFDeriv_subset l h)
    rw [image_eq_zero_of_notMem_tsupport h',norm_zero,mul_zero]
    exact (half_pos hε).le
  have h₁ : ‖x‖^(k+1)*‖iteratedFDeriv ℝ l g x‖ ≤ C := by
    rw [show ⇑g = (fun y => b (R⁻¹ • y) • tensor f y) from funext (restrict_tensor hR f)]
    exact hC R hR x
  have h₂ : ‖x‖^(k+1)*‖iteratedFDeriv ℝ l u x‖ ≤ M := by
    change ‖x‖^(k+1)*‖iteratedFDeriv ℝ l (⇑g - ⇑(tensor f)) x‖ ≤ _
    rw [iteratedFDeriv_sub_apply (g.contDiffAt l) ((tensor f).contDiffAt l)]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le ..) (by positivity : 0 ≤ ‖x‖^(k+1))).trans ?_
    rw [mul_add]
    exact add_le_add h₁ (SchwartzMap.le_seminorm ℂ (k+1) l (tensor f) x)
  have hp := zero_lt_one.trans_le (hR.trans (not_lt.mp hx))
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc,← pow_succ']
  exact h₂.trans (((div_lt_iff₀ (half_pos hε)).mp h).le.trans
    (mul_le_mul_of_nonneg_right (not_lt.mp hx) (half_pos hε).le))

end
end ConformalQFT.Spacetime.Wick
