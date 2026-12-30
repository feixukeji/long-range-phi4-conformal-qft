import ConformalQFT.WightmanRealLaw

/-! A real motion with constant denominator one is an affine Lorentz
isometry. Its pullback on the full Schwartz kernel space is continuous. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace
namespace ConformalQFT.Spacetime.Projective
open Wick
noncomputable section
set_option maxHeartbeats 1350000
variable {A B : Motion} {n : ℕ} {Δ : ℝ} {f g : Test}

def Flat (A : Motion) := ∀ x, denominator A.val x = 1

lemma Flat.inv (h : Flat A) : Flat A⁻¹ := by
  let D := {x | denominator (A⁻¹).val x = 1}
  have hc : IsClosed D := isClosed_eq (smooth_denom _).continuous continuous_const
  have ho : IsOpen D := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have h₀ : denominator (A⁻¹).val x ≠ 0 := by
      rw [show denominator (A⁻¹).val x = 1 from hx]; norm_num
    filter_upwards [(smooth_denom _).continuous.continuousAt.eventually_ne h₀] with y hy
    have h' := denominator_comp A hy
    rw [mul_inv_cancel,Motion.one_val,denominator_one,h,one_mul] at h'
    exact h'.symm
  have hn : D.Nonempty := by
    refine ⟨chart A.val 0,?_⟩
    change denominator _ _ = _
    rw [denominator_reverse (show denominator A.val 0 ≠ 0 by rw [h]; norm_num),h,inv_one]
  intro x
  change x ∈ D
  rw [IsClopen.eq_univ ⟨hc,ho⟩ hn]
  exact mem_univ _

lemma Flat.mul (h : Flat A) (k : Flat B) : Flat (A*B) := by
  intro x
  rw [denominator_comp A (show denominator B.val x ≠ 0 by rw [k]; norm_num),h,k,mul_one]

lemma Flat.ne (h : Flat A) (x : R3) : denominator A.val x ≠ 0 := by rw [h]; norm_num

lemma Flat.onto (h : Flat A) : Function.Surjective (chart A.val) := by
  intro x
  refine ⟨chart (A⁻¹).val x,?_⟩
  simpa only [inv_inv] using chart_reverse (h.inv.ne x)

lemma Flat.interval_eq (h : Flat A) (x y : R3) :
    Spacetime.interval (chart A.val x-chart A.val y) = Spacetime.interval (x-y) := by
  simpa only [h x,h y,one_mul] using (real_interval (h.ne x) (h.ne y)).symm

lemma sign_ext {a b : R3} (h : ∀ x, ⟪signMap x,a⟫_ℝ = ⟪signMap x,b⟫_ℝ) : a = b := by
  apply ext_inner_left ℝ
  intro x
  obtain ⟨y,hy⟩ := timePlane.linear.surjective x
  rw [← hy]
  exact h y

lemma Flat.affine (h : Flat A) :
    ∃ L : R3 ≃L[ℝ] R3, ∀ x, chart A.val x = L x + chart A.val 0 := by
  let g (x : R3) := chart A.val x-chart A.val 0
  have hg : Function.Bijective g := by
    refine ⟨fun x y h' => chart_inj (h.ne x) (h.ne y) (sub_left_injective h'),fun y => ?_⟩
    obtain ⟨x,hx⟩ := h.onto (y+chart A.val 0)
    exact ⟨x,by simp [g,hx]⟩
  have hq (x) : interval (g x) = interval x := by simp only [g,h.interval_eq,sub_zero]
  have hi (x y) : ⟪signMap (g x),g y⟫_ℝ = ⟪signMap x,y⟫_ℝ := by
    have he : interval (g x-g y) = interval (x-y) := by
      unfold g
      rw [sub_sub_sub_cancel_right,h.interval_eq]
    have hp (u v) : 2*⟪signMap u,v⟫_ℝ = interval u + interval v - interval (u-v) := by
      rw [sign_pair]
      simp only [interval,PiLp.sub_apply]; ring
    exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
      ((hp _ _).trans (by rw [hq,hq,he,← hp]))
  let L : R3 →ₗ[ℝ] R3 := {
    toFun := g
    map_add' x y := by
      refine sign_ext fun z => ?_
      obtain ⟨w,rfl⟩ := hg.2 z
      rw [inner_add_right,hi,hi,hi,inner_add_right]
    map_smul' c x := by
      refine sign_ext fun z => ?_
      obtain ⟨w,rfl⟩ := hg.2 z
      rw [RingHom.id_apply,inner_smul_right,hi,hi,inner_smul_right] }
  exact ⟨(LinearEquiv.ofBijective L hg).toContinuousLinearEquiv,fun x =>
    (sub_add_cancel (chart A.val x) _).symm⟩

lemma Flat.comp_kernel (h : Flat A) (n : ℕ) :
    ∃ T : Kernel n →L[ℂ] Kernel n, ∀ f x, T f x = f (push A x) := by
  obtain ⟨L,hL⟩ := h.affine
  let P : Sites n ≃L[ℝ] Sites n := ContinuousLinearEquiv.piCongrRight fun _ => L
  let b : Sites n := fun _ => chart A.val 0
  let T := (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ P).comp
    (SchwartzMap.compSubConstCLM ℂ (-b) (F := ℂ))
  refine ⟨T,fun f x => ?_⟩
  change f (P x- -b) = _
  rw [sub_neg_eq_add,show push A x = P x+b from funext fun i => hL (x i)]

lemma Flat.transforms_iff (h : Flat A) : transforms Δ A.val f g ↔
    ∀ x, g (chart A.val x) = f x := by
  constructor
  · intro hg x
    have hp : 0 < denominator A.val x := by rw [h]; norm_num
    rw [hg.density_eq,density_forward hp,h,Real.one_rpow,one_mul]
  intro hg
  have hc : Continuous (chart (A⁻¹).val) :=
    continuous_iff_continuousAt.mpr fun x => (smooth_chart (h.inv.ne x)).continuousAt
  have hr (y) : chart A.val (chart (A⁻¹).val y) = y := by
    simpa only [inv_inv] using chart_reverse (h.inv.ne y)
  refine ⟨fun x _ => by rw [h]; norm_num,?_,fun x _ => by rw [hg,h,Real.one_rpow,one_mul]⟩
  have hs : tsupport g ⊆ chart (A⁻¹).val ⁻¹' tsupport f := by
    refine closure_minimal (fun y hy => subset_tsupport _ ?_) ((isClosed_tsupport f).preimage hc)
    change f (chart (A⁻¹).val y) ≠ 0
    rwa [← hg,hr]
  exact fun y hy => ⟨_,hs hy,hr y⟩

end
end ConformalQFT.Spacetime.Projective
