import ConformalQFT.WightmanRepresentation

/-! Moving the imaginary heights in a local coordinate patch.
Only holomorphy near the support is required. The differentiation
formula uses the real direction of the same complex line. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1400000
attribute [local instance] sites_haar
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {n : ℕ} {t : ℝ} {f : Kernel n} {F : Points n → H}

lemma testDeriv_support (v : Sites n) (f : Kernel n) :
    tsupport (testDeriv v f) ⊆ tsupport f := tsupport_fderiv_apply_subset ℝ v

lemma boundaryDeriv_support (v : Sites n) (f : Kernel n) :
    tsupport (boundaryDeriv v f) ⊆ tsupport f := by
  apply Subset.trans _ (testDeriv_support v f)
  exact tsupport_smul_subset_right (fun _ => -Complex.I) (⇑(testDeriv v f))

omit [CompleteSpace H] in
lemma compact_pairing {G : Sites n → H} (hf : HasCompactSupport f)
    (h : ∀ x ∈ tsupport f, ContinuousAt G x) : Integrable (fun x => f x • G x) := by
  have hc : ContinuousOn (fun x => f x • G x) (tsupport f) :=
    f.continuous.continuousOn.smul fun x hx => (h x hx).continuousWithinAt
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp (hc.integrableOn_compact hf)
  intro x hx
  exact subset_tsupport f fun he => hx (by simp [he])

def verticalPoint (p : ℝ × Sites n) := plane (height p.1) p.2

@[fun_prop] lemma verticalPoint_cont : Continuous (verticalPoint (n := n)) := by
  unfold verticalPoint
  simp only [plane_eq,height]
  fun_prop

def slopeAt (F : Points n → H) (t : ℝ) (x : Sites n) :=
  fderiv ℂ F (plane (height t) x) (realSites (clock n))

lemma slopeAt_cont {x : Sites n} (ha : AnalyticAt ℂ F (plane (height t) x)) :
    ContinuousAt (Function.uncurry (slopeAt F)) (t,x) := by
  have h : ContinuousAt (fderiv ℂ F ∘ verticalPoint) (t,x) :=
    ha.fderiv.continuousAt.comp (f := verticalPoint) (x := (t,x)) verticalPoint_cont.continuousAt
  exact h.clm_apply continuousAt_const

omit [CompleteSpace H] in
lemma space_line {x : Sites n} (ha : AnalyticAt ℂ F (plane (height t) x)) :
    HasLineDerivAt ℝ (fun y => F (plane (height t) y)) (slopeAt F t x) x (clock n) := by
  have h : HasDerivAt (fun r : ℝ => plane (height t+r) x) (realSites (clock n)) 0 := by
    have h₁ : HasDerivAt (fun r : ℝ => height t+r) (1:ℂ) 0 := by
      simpa using! (Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).const_add (height t)
    simp only [plane_eq]
    simpa only [one_smul] using! (h₁.smul_const (realSites (clock n))).const_add (realSites x)
  have hh := (ha.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 h (by simp)
  simpa only [HasLineDerivAt,Function.comp_def,plane_shift,slopeAt] using! hh

omit [CompleteSpace H] in
lemma time_line {x : Sites n} (ha : AnalyticAt ℂ F (plane (height t) x)) :
    HasDerivAt (fun s => F (plane (height s) x)) (Complex.I • slopeAt F t x) t := by
  have h : HasDerivAt (fun s : ℝ => plane (height s) x) (Complex.I • realSites (clock n)) t := by
    have h₁ : HasDerivAt height Complex.I t := by
      simpa using! (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
    exact (h₁.smul_const _).const_add (realSites x)
  have hh := (ha.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h
  rw [slopeAt,← map_smul]
  exact hh

def pairAt (F : Points n → H) (f : Kernel n) (t : ℝ) :=
  ∫ x, f x • F (plane (height t) x)

lemma compact_deriv (hf : HasCompactSupport f)
    (ha : ∀ x ∈ tsupport f, AnalyticAt ℂ F (plane (height t) x)) :
    HasDerivAt (pairAt F f) (pairAt F (boundaryDeriv (clock n) f) t) t := by
  let v := clock n
  let G (s : ℝ) (x : Sites n) := F (plane (height s) x)
  have hI {s : ℝ} (h : ∀ x ∈ tsupport f, AnalyticAt ℂ F (plane (height s) x))
      {g : Kernel n} (hg : tsupport g ⊆ tsupport f) : Integrable (fun x => g x • G s x) :=
    compact_pairing (hf.isCompact.of_isClosed_subset (isClosed_tsupport _) hg) fun x hx =>
      (h x (hg hx)).continuousAt.comp (plane_continuous _).continuousAt
  have hs (x) (hx : x ∈ tsupport f) : ContinuousAt (slopeAt F t) x :=
    (slopeAt_cont (ha x hx)).comp (f := fun y => (t,y)) (by fun_prop)
  have hi := compact_pairing hf hs
  have he : (∫ x, f x • slopeAt F t x) = -∫ x, testDeriv v f x • G t x := by
    exact integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := ContinuousLinearMap.lsmul ℝ ℂ) (v := v)
      (f := ⇑f) (f' := ⇑(testDeriv v f)) (g := G t) (g' := slopeAt F t)
      (hI ha (testDeriv_support v f)) hi (hI ha Subset.rfl)
      (fun x _ => (f.hasFDerivAt x).hasLineDerivAt v) (fun x hx => space_line (ha x hx))
  obtain ⟨C,hC⟩ := hf.isCompact.exists_bound_of_continuousOn
    (show ContinuousOn (slopeAt F t) (tsupport f) from fun x hx => (hs x hx).continuousWithinAt)
  have hh : ∀ᶠ s in 𝓝 t, ∀ x ∈ tsupport f, AnalyticAt ℂ F (plane (height s) x) ∧
      ‖slopeAt F s x‖ < C+1 := by
    refine hf.isCompact.eventually_forall_of_forall_eventually fun x hx => ?_
    exact ((verticalPoint_cont.tendsto (t,x)).eventually (ha x hx).eventually_analyticAt).and
      ((slopeAt_cont (ha x hx)).norm.eventually (gt_mem_nhds ((hC _ hx).trans_lt (lt_add_one _))))
  let B (s : ℝ) (x : Sites n) := f x • G s x
  let B' (s : ℝ) (x : Sites n) := f x • Complex.I • slopeAt F s x
  have hD : HasDerivAt (pairAt F f) (∫ x, B' t x) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := B) (F' := B') (bound := fun x => ‖f x‖*(C+1)) hh
      (hh.mono fun s h => (hI (fun x hx => (h x hx).1) (g := f) Subset.rfl).aestronglyMeasurable)
      (hI ha Subset.rfl) (compact_pairing hf (G := fun x => Complex.I • slopeAt F t x)
        (fun x hx => continuousAt_const.smul (hs x hx))).aestronglyMeasurable
      ?_ (f.integrable.norm.mul_const _) ?_).2
    · refine ae_of_all _ fun x s h => ?_
      by_cases hx : x ∈ tsupport f
      · dsimp only [B']
        rw [norm_smul,norm_smul,Complex.norm_I,one_mul]
        exact mul_le_mul_of_nonneg_left (h x hx).2.le (norm_nonneg _)
      simp [B',image_eq_zero_of_notMem_tsupport hx]
    refine ae_of_all _ fun x s h => ?_
    by_cases hx : x ∈ tsupport f
    · exact (time_line (h x hx).1).const_smul (f x)
    simp only [B,B',image_eq_zero_of_notMem_tsupport hx,zero_smul]
    exact hasDerivAt_const _ _
  have heq : (∫ x, B' t x) = pairAt F (boundaryDeriv v f) t := by
    have hD (x) : boundaryDeriv v f x = -Complex.I • testDeriv v f x := rfl
    simp only [B',smul_comm (f _) Complex.I,integral_smul,he,smul_neg,pairAt,hD,smul_assoc,
      neg_smul,integral_neg]
    rfl
  rwa [heq] at hD

end
end ConformalQFT.Spacetime.Wick
