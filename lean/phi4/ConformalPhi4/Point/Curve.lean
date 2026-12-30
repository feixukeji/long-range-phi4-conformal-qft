import ConformalPhi4.Limit.ScaleDerivative

/-! 公共紧支上的光滑曲线。用混合导数对称性把时间微分传过任意空间偏导。 -/
open MeasureTheory Filter Topology Set
open scoped ContDiff
namespace ConformalPhi4.Point
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Limit
set_option maxHeartbeats 800000

structure Curve (F : ℝ → Test) : Prop where
  smooth : ContDiff ℝ ∞ (fun p : ℝ × R3 => F p.1 p.2)
  support : ∃ K : Set R3, IsCompact K ∧ ∀ s, tsupport (F s) ⊆ K

namespace Curve
variable {F G : ℝ → Test}

theorem compact (h : Curve F) (t : ℝ) : HasCompactSupport (F t) := by
  obtain ⟨K,hK,hF⟩ := h.support
  exact hK.of_isClosed_subset (isClosed_tsupport _) (hF t)

private lemma time {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ × E → ℝ} (hu : ContDiff ℝ ∞ u) (t : ℝ) (x : E) :
    HasDerivAt (fun s => u (s,x)) (fderiv ℝ u (t,x) (1,0)) t :=
  ((hu.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x)))

theorem derivative (h : Curve F) : ∃ G : ℝ → Test, Curve G ∧
    ∀ t x, HasDerivAt (fun s => F s x) (G t x) t := by
  let u := fun p : ℝ × R3 => F p.1 p.2
  let v := fun p => fderiv ℝ u p (1,0)
  have hu : ContDiff ℝ ∞ u := h.smooth
  have hv : ContDiff ℝ ∞ v :=
    (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  obtain ⟨K,hK,hf⟩ := h.support
  have hs (t : ℝ) : tsupport (fun x => v (t,x)) ⊆ K := by
    refine closure_minimal (fun x hx => ?_) hK.isClosed
    by_contra hn
    have he : (fun s => u (s,x)) = fun _ => 0 :=
      funext fun s => image_eq_zero_of_notMem_tsupport (f := F s) fun hm => hn (hf s hm)
    have hd := time hu t x
    rw [he] at hd
    exact hx (hd.unique (hasDerivAt_const t (0:ℝ)))
  have hc (t) : HasCompactSupport (fun x => v (t,x)) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (hs t)
  exact ⟨fun t => (hc t).toSchwartzMap (hv.comp (contDiff_const.prodMk contDiff_id)),
    ⟨hv,K,hK,hs⟩,time hu⟩

private def word (F : ℝ → Test) (l : List (Fin 3)) (p : ℝ × E3) : ℝ :=
  (pw l (raw (F p.1)) : E3 → ℝ) p.2

private lemma word_cons {l : List (Fin 3)} (i : Fin 3)
    (h : ContDiff ℝ ∞ (word F l)) :
    word F (i :: l) = fun p => fderiv ℝ (word F l) p (0, ev i) := by
  funext p
  have hd := (h.differentiable (by simp) p).hasFDerivAt.comp p.2
    ((hasFDerivAt_const p.1 p.2 (𝕜 := ℝ)).prodMk (hasFDerivAt_id p.2))
  change fderiv ℝ (word F l ∘ fun y => (p.1, id y)) p.2 (ev i) = _
  rw [hd.fderiv]
  rfl

private lemma word_smooth (h : Curve F) (l : List (Fin 3)) :
    ContDiff ℝ ∞ (word F l) := by
  induction l with
  | nil => exact h.smooth.comp (contDiff_fst.prodMk (euclid.contDiff.comp contDiff_snd))
  | cons i l ih =>
    rw [word_cons i ih]
    exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private lemma word_time (h : Curve F) (hg : Curve G)
    (hd : ∀ t x, HasDerivAt (fun s => F s x) (G t x) t) (l : List (Fin 3)) :
    word G l = fun p => fderiv ℝ (word F l) p (1,0) := by
  induction l with
  | nil =>
    funext p
    exact (hd p.1 (euclid p.2)).unique (time (h.word_smooth []) p.1 p.2)
  | cons i l ih =>
    have hs := h.word_smooth l
    have ht := (hs.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
    rw [word_cons i (hg.word_smooth l),word_cons i hs,ih]
    funext p
    have he (z : ℝ × E3) := ((ht p).hasFDerivAt.clm_apply (hasFDerivAt_const z p)).fderiv
    have sym : IsSymmSndFDerivAt ℝ (word F l) p :=
      hs.contDiffAt.isSymmSndFDerivAt (by
        rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
    rw [he, he]
    simpa using sym (0,ev i) (1,0)

theorem word_deriv (h : Curve F) (hg : Curve G)
    (hd : ∀ t x, HasDerivAt (fun s => F s x) (G t x) t)
    (l : List (Fin 3)) (t : ℝ) (x : E3) :
    HasDerivAt (fun s => (pw l (raw (F s)) : E3 → ℝ) x)
      ((pw l (raw (G t)) : E3 → ℝ) x) t := by
  change HasDerivAt (fun s => word F l (s,x)) (word G l (t,x)) t
  rw [h.word_time hg hd]
  exact time (h.word_smooth l) t x

theorem tests (h : Curve F) {I : Set ℝ} (hi : IsCompact I) : Tests (F '' I) := by
  obtain ⟨K,hK,hF⟩ := h.support
  constructor
  · refine ⟨K,hK,?_⟩
    rintro _ ⟨s,_,rfl⟩; exact hF s
  intro l
  let J := euclid ⁻¹' K
  have hj : IsCompact J := euclid.toHomeomorph.isCompact_preimage.mpr hK
  obtain ⟨M,hM⟩ := (hi.prod hj).exists_bound_of_continuousOn
    (h.word_smooth l).continuous.continuousOn
  refine ⟨|M|,?_⟩
  rintro _ ⟨s,hs,rfl⟩ x
  by_cases hx : x ∈ J
  · exact (hM (s,x) ⟨hs,hx⟩).trans (le_abs_self _)
  have hz : ∀ y ∈ Jᶜ, (pw l (raw (F s)) : E3 → ℝ) y = 0 := by
    clear hM
    induction l with
    | nil =>
      intro y hy
      exact image_eq_zero_of_notMem_tsupport (f := F s) (x := euclid y) fun hn => hy (hF s hn)
    | cons i l ih => exact pd_loc hj.isClosed.isOpen_compl i ih
  rw [hz x hx,abs_zero]
  exact abs_nonneg _

end Curve
end
end ConformalPhi4.Point
