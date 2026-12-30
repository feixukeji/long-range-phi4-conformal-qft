import ConformalPhi4.BMS.FluctuationIntegral
import Mathlib.Analysis.Calculus.MeanValue

/-! Pointwise compactness for bounded multilinear forms. A uniform
modulus for the next derivative suffices to differentiate the limit
in the operator norm. The filter may be a free ultrafilter. -/
namespace ConformalQFT.Lattice.WeakJet
open Filter Topology Set
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : ℕ}
    {l : Filter ι} {A : ι → E [×j]→L[ℝ] ℂ} {a : E [×j]→L[ℝ] ℂ}

lemma scalar_limit (U : Ultrafilter ι) {f : ι → ℂ} {C : ℝ}
    (hb : ∀ᶠ i in (U : Filter ι), ‖f i‖ ≤ C) :
    ∃ y, Tendsto f (U : Filter ι) (𝓝 y) := by
  have h : ∀ᶠ i in (U : Filter ι), f i ∈ Metric.closedBall (0:ℂ) C :=
    hb.mono fun _ hi => mem_closedBall_zero_iff.mpr hi
  obtain ⟨b,_,ht⟩ := (isCompact_closedBall (0:ℂ) C).ultrafilter_le_nhds' (U.map f) h
  exact ⟨b,ht⟩

lemma compact (U : Ultrafilter ι) {C : ℝ} (hb : ∀ᶠ i in (U : Filter ι), ‖A i‖ ≤ C) :
    ∃ a : E [×j]→L[ℝ] ℂ, ∀ v, Tendsto (fun i => A i v) (U : Filter ι) (𝓝 (a v)) := by
  have he (v : Fin j → E) : ∀ᶠ i in (U : Filter ι), ‖A i v‖ ≤ C * ∏ k, ‖v k‖ :=
    hb.mono fun i hi => ((A i).le_opNorm v).trans (mul_le_mul_of_nonneg_right hi (by positivity))
  choose b ht using fun v => scalar_limit U (he v)
  let B : MultilinearMap ℝ (fun _ : Fin j => E) ℂ :=
    { toFun := b
      map_update_add' := by
        intro _ v i x y
        refine tendsto_nhds_unique (ht _) ?_
        simp only [ContinuousMultilinearMap.map_update_add]
        exact (ht _).add (ht _)
      map_update_smul' := by
        intro _ v i c x
        refine tendsto_nhds_unique (ht _) ?_
        simp only [ContinuousMultilinearMap.map_update_smul]
        exact (ht _).const_smul c }
  exact ⟨B.mkContinuous C (fun v => le_of_tendsto (ht v).norm (he v)),ht⟩

lemma norm_le [l.NeBot] {C : ℝ} (hc : 0 ≤ C)
    (ht : ∀ v, Tendsto (fun i => A i v) l (𝓝 (a v))) (hb : ∀ᶠ i in l, ‖A i‖ ≤ C) :
    ‖a‖ ≤ C := by
  refine ContinuousMultilinearMap.opNorm_le_bound hc fun v => le_of_tendsto (ht v).norm ?_
  exact hb.mono fun i hi => ((A i).le_opNorm v).trans (mul_le_mul_of_nonneg_right hi (by positivity))

lemma moving {v : ι → Fin j → E} {w : Fin j → E} {C : ℝ}
    (ht : Tendsto (fun i => A i w) l (𝓝 (a w))) (hb : ∀ᶠ i in l, ‖A i‖ ≤ C)
    (hv : Tendsto v l (𝓝 w)) :
    Tendsto (fun i => A i (v i)) l (𝓝 (a w)) := by
  have hz : Tendsto (fun i => A i (v i) - A i w) l (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall
      fun i => norm_nonneg _) (g := fun i => C * Fintype.card (Fin j) *
      max ‖v i‖ ‖w‖ ^ (Fintype.card (Fin j)-1) * ‖v i-w‖) ?_ ?_)
    · filter_upwards [hb] with i hi
      refine ((A i).norm_image_sub_le _ _).trans ?_
      gcongr
    · simpa only [sub_self,norm_zero,mul_zero] using
        (((hv.norm.max (tendsto_const_nhds (x := ‖w‖))).pow (Fintype.card (Fin j)-1)).const_mul
          (C * Fintype.card (Fin j))).mul (hv.sub_const w).norm
  simpa only [sub_add_cancel,zero_add] using hz.add ht

lemma moving_both {J : ι → E → E [×j]→L[ℝ] ℂ}
    {v : ι → Fin j → E} {w : Fin j → E} {y : ι → E} {x : E} {C : ℝ}
    (ht : Tendsto (fun i => J i x w) l (𝓝 (a w))) (hb : ∀ᶠ i in l, ‖J i x‖ ≤ C)
    (he : ∀ ε > (0:ℝ), ∃ r > (0:ℝ), ∀ᶠ i in l, ∀ z ∈ Metric.ball x r, ‖J i z - J i x‖ ≤ ε)
    (hy : Tendsto y l (𝓝 x)) (hv : Tendsto v l (𝓝 w)) :
    Tendsto (fun i => J i (y i) (v i)) l (𝓝 (a w)) := by
  have h₁ : Tendsto (fun i => ‖J i (y i) - J i x‖) l (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun b h => Eventually.of_forall fun i =>
      h.trans_le (norm_nonneg (J i (y i) - J i x)),fun b h => ?_⟩
    obtain ⟨r,hr,hb⟩ := he (b/2) (by positivity)
    filter_upwards [hb,hy (Metric.ball_mem_nhds x hr)] with i hi hi'
    exact (hi _ hi').trans_lt (half_lt_self h)
  have h₂ : Tendsto (fun i => J i (y i) (v i) - J i x (v i)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun i => norm_nonneg (J i (y i) (v i) - J i x (v i)))
      (fun i => (J i (y i) - J i x).le_opNorm (v i)) ?_
    have hprod := tendsto_finsetProd Finset.univ fun k _ => (tendsto_pi_nhds.mp hv k).norm
    simpa only [zero_mul] using h₁.mul hprod
  have h₃ := moving (A := fun i => J i x) (a := a) ht hb hv
  simpa only [sub_add_cancel,zero_add] using h₂.add h₃

variable {F : ι → E → ℂ} {f : E → E [×j]→L[ℝ] ℂ}

lemma continuity (f : E → E [×j]→L[ℝ] ℂ) (x : E) {M : E → ℝ}
    (hb : ∀ y, ‖f y - f x‖ ≤ M y) (ht : Tendsto M (𝓝 x) (𝓝 0)) : ContinuousAt f x := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun y => norm_nonneg (f y - f x)) hb ht

lemma derivative [l.NeBot] (x : E) {D : E [×(j+1)]→L[ℝ] ℂ}
    (ht : ∀ y v, Tendsto (fun i => iteratedFDeriv ℝ j (F i) y v) l (𝓝 (f y v)))
    (hd : ∀ v, Tendsto (fun i => iteratedFDeriv ℝ (j+1) (F i) x v) l (𝓝 (D v)))
    (hs : ∀ᶠ i in l, Differentiable ℝ (iteratedFDeriv ℝ j (F i)))
    (he : ∀ ε > (0:ℝ), ∃ r > (0:ℝ), ∀ᶠ i in l, ∀ y ∈ Metric.ball x r,
      ‖iteratedFDeriv ℝ (j+1) (F i) y - iteratedFDeriv ℝ (j+1) (F i) x‖ ≤ ε) :
    HasFDerivAt f D.curryLeft x := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r,hr,hbound⟩ := he ε hε
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  let J := fun i => iteratedFDeriv ℝ j (F i)
  let W := fun i => J i y - J i x - fderiv ℝ (J i) x (y-x)
  refine norm_le (A := W) (l := l) (by positivity : 0 ≤ ε*‖y-x‖) (fun v => ?_) ?_
  · have ht' := hd (Fin.cons (y-x) v)
    simp only [iteratedFDeriv_succ_apply_left,Fin.cons_zero,Fin.tail_cons] at ht'
    simp only [W,J,sub_apply,ContinuousMultilinearMap.curryLeft_apply]
    exact ((ht y v).sub (ht x v)).sub ht'
  · filter_upwards [hs,hbound] with i hi hb
    refine (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le'
      (f := J i) (fun z _ => hi z) (fun z hz => ?_) (Metric.mem_ball_self hr) hy
    have h := hb z hz
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => E) ℂ
    rw [← dist_eq_norm,iteratedFDeriv_succ_eq_comp_left,Function.comp_apply,Function.comp_apply,
      e.symm.isometry.dist_eq,dist_eq_norm] at h
    exact h

lemma identify (J : ∀ j : ℕ, j ≤ 9 → E → E [×j]→L[ℝ] ℂ)
    (hd : ∀ j, ∀ hj : j < 9, ∀ x, HasFDerivAt (J j hj.le) ((J (j+1) hj x).curryLeft) x) :
    ∀ j, ∀ hj : j ≤ 9, iteratedFDeriv ℝ j (fun x => J 0 (by decide) x Fin.elim0) = J j hj := by
  intro j hj
  induction j with
  | zero =>
    ext1 x
    ext1 v
    rw [iteratedFDeriv_zero_apply,show v = Fin.elim0 from Subsingleton.elim ..]
  | succ j ih =>
    funext x
    rw [iteratedFDeriv_succ_eq_comp_left,ih (by omega),Function.comp_apply,(hd j hj x).fderiv]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => E) ℂ).symm_apply_apply _

end
end ConformalQFT.Lattice.WeakJet
