import ConformalQFT.WightmanChart
import ConformalQFT.WightmanTranslate

/-! Transport of real test densities on a positive chart. Compactness is
used for existence, not for the uniqueness or composition law. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped ContDiff
namespace ConformalQFT.Spacetime
noncomputable section
set_option maxHeartbeats 950000
variable {Δ : ℝ} {A B : Motion} {f g h : Test}

def density (Δ : ℝ) (A : Motion) (f : Test) (y : R3) :=
  if 0 < denominator (A⁻¹).val y then
    denominator (A⁻¹).val y ^ (Δ-3) * f (chart (A⁻¹).val y)
  else 0

lemma density_forward {x : R3} (hx : 0 < denominator A.val x) (Δ : ℝ) (f : Test) :
    density Δ A f (chart A.val x) = denominator A.val x ^ (3-Δ) * f x := by
  rw [density,denominator_reverse hx.ne',if_pos (inv_pos.mpr hx),chart_reverse hx.ne',
    Real.inv_rpow hx.le,← Real.rpow_neg hx.le,neg_sub]

lemma density_support (Δ : ℝ) (A : Motion) (f : Test) :
    Function.support (density Δ A f) ⊆ chart A.val '' tsupport f := by
  intro y hy
  change density Δ A f y ≠ 0 at hy
  unfold density at hy
  split at hy
  next h =>
    have he := chart_reverse (A := A⁻¹) h.ne'
    rw [inv_inv] at he
    exact ⟨_,subset_tsupport _ (right_ne_zero_of_mul hy),he⟩
  exact (hy rfl).elim

lemma transforms.density_eq (hg : transforms Δ A.val f g) : ⇑g = density Δ A f := by
  funext y
  by_cases h : y ∈ chart A.val '' tsupport f
  · obtain ⟨x,hx,rfl⟩ := h
    rw [density_forward (hg.1 x hx),hg.2.2 x hx]
  rw [image_eq_zero_of_notMem_tsupport (mt (@hg.2.1 y) h)]
  exact (not_not.mp (mt (@density_support Δ A f y) h)).symm

lemma transforms.unique (hg : transforms Δ A.val f g) (hh : transforms Δ A.val f h) : g = h :=
  DFunLike.coe_injective (hg.density_eq.trans hh.density_eq.symm)

lemma transforms.comp (hg : transforms Δ B.val f g) (hh : transforms Δ A.val g h)
    (ha : ∀ x ∈ tsupport f, 0 < denominator A.val (chart B.val x)) :
    transforms Δ (A*B).val f h := by
  refine ⟨fun x hx => ?_, fun y hy => ?_,fun x hx => ?_⟩
  · rw [denominator_comp _ (hg.1 x hx).ne']
    exact mul_pos (ha x hx) (hg.1 x hx)
  · obtain ⟨z,hz,rfl⟩ := hh.2.1 hy
    obtain ⟨x,hx,rfl⟩ := hg.2.1 hz
    exact ⟨x,hx,chart_comp A (hg.1 x hx).ne'⟩
  · rw [chart_comp _ (hg.1 x hx).ne',denominator_comp _ (hg.1 x hx).ne',
      Real.mul_rpow (ha x hx).le (hg.1 x hx).le,mul_assoc,← hg.2.2 x hx,hh.density_eq,
      density_forward (ha x hx)]

lemma compact_density (Δ : ℝ) (hf : HasCompactSupport f)
    (ha : ∀ x ∈ tsupport f, 0 < denominator A.val x) :
    HasCompactSupport (density Δ A f) ∧
      tsupport (density Δ A f) ⊆ chart A.val '' tsupport f := by
  have hc : IsCompact (chart A.val '' tsupport f) :=
    IsCompact.image_of_continuousOn hf (fun x hx =>
      (smooth_chart (ha x hx).ne').continuousAt.continuousWithinAt)
  have hs := closure_minimal (density_support Δ A f) hc.isClosed
  exact ⟨hc.of_isClosed_subset (isClosed_tsupport _) hs,hs⟩

lemma transforms_exists (Δ : ℝ) (hf : HasCompactSupport f)
    (ha : ∀ x ∈ tsupport f, 0 < denominator A.val x) :
    ∃ g : Test, transforms Δ A.val f g := by
  obtain ⟨hc,hs⟩ := compact_density Δ hf ha
  have h : ContDiff ℝ ∞ (density Δ A f) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport (density Δ A f)
    · obtain ⟨x,hx,rfl⟩ := hs hy
      have hd : 0 < denominator (A⁻¹).val (chart A.val x) := by
        rw [denominator_reverse (ha x hx).ne']
        exact inv_pos.mpr (ha x hx)
      refine (((smooth_denom _).contDiffAt.rpow_const_of_ne (p := Δ-3) hd.ne').mul
        ((f.smooth ⊤).contDiffAt.comp _ (smooth_chart hd.ne'))).congr_of_eventuallyEq ?_
      filter_upwards [((smooth_denom _).continuous.tendsto _).eventually (lt_mem_nhds hd)]
        with z hz
      exact if_pos hz
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hy] with z hz
    exact image_eq_zero_of_notMem_tsupport hz
  exact ⟨hc.toSchwartzMap h,ha,hs,fun x hx => density_forward (ha x hx) Δ f⟩

lemma transforms_list (Δ : ℝ) (A : Motion) (F : List Test)
    (hc : ∀ f ∈ F, HasCompactSupport f)
    (ha : ∀ f ∈ F, ∀ x ∈ tsupport f, 0 < denominator A.val x) :
    ∃ G, List.Forall₂ (transforms Δ A.val) F G := by
  induction F with
  | nil => exact ⟨[],.nil⟩
  | cons f F ih =>
    obtain ⟨g,hg⟩ := transforms_exists Δ (hc f (by simp)) (ha f (by simp))
    obtain ⟨G,hG⟩ := ih (fun u hu => hc u (List.mem_cons_of_mem _ hu))
      (fun u hu => ha u (List.mem_cons_of_mem _ hu))
    exact ⟨g :: G,.cons hg hG⟩

lemma transforms_translation (Δ : ℝ) (a : R3) (f : Test) :
    transforms Δ (translation a).val f (SchwartzMap.compSubConstCLM ℝ a f) := by
  refine ⟨by simp, ?_,fun x _ => ?_⟩
  · let e := Homeomorph.subRight a
    change tsupport (f ∘ e) ⊆ _
    rw [tsupport_comp_eq_preimage]
    exact fun y hy => ⟨y-a,hy,by simp⟩
  · rw [translation_chart,translation_denom,Real.one_rpow,one_mul]
    change f (x+a-a) = f x
    rw [add_sub_cancel_right]

end
end ConformalQFT.Spacetime
