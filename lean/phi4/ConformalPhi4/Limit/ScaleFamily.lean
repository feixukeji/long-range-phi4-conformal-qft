import ConformalPhi4.Limit.ScalePath

open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff
open Abstract (scale scale_apply)
variable {Δ t h : ℝ} {f : Test} {K : Set ℝ}

lemma scale_tests (Δ : ℝ) (hf : HasCompactSupport f) (hK : IsCompact K) :
    Tests ((fun t => scale Δ t f) '' K) := by
  constructor
  · let U := fun p : ℝ × R3 => Real.exp p.1 • p.2
    have hc : Continuous U := by unfold U; fun_prop
    have hi := (hK.prod hf.isCompact).image hc
    refine ⟨_,hi,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    refine closure_minimal (fun x hx => ?_) hi.isClosed
    have hx' : (Real.exp t)⁻¹ • x ∈ tsupport f := subset_tsupport _ (right_ne_zero_of_mul hx)
    exact ⟨⟨t,_⟩,⟨ht,hx'⟩,smul_inv_smul₀ (Real.exp_pos t).ne' _⟩
  intro l
  obtain ⟨B,hB,hb⟩ := CD.ex_sup (pw_cpt (raw_compact hf) l)
  have hc : Continuous (fun t : ℝ => Real.exp (t * (Δ-3-l.length))) := by fun_prop
  obtain ⟨C,hc'⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|C| * B,?_⟩
  rintro _ ⟨t,ht,rfl⟩ x
  rw [scale_word,abs_mul]
  exact mul_le_mul ((hc' t ht).trans (le_abs_self _)) (hb _) (abs_nonneg _) (abs_nonneg _)

def lines (S U : Set Test) : Set Test :=
  {v | ∃ f ∈ S, ∃ k ∈ U, ∃ c : ℝ, |c| ≤ 3 ∧ v = f + c • k}

lemma Tests.lines {S U : Set Test} (hs : Tests S) (hu : Tests U) : Tests (lines S U) := by
  constructor
  · obtain ⟨K,hK,h1⟩ := hs.1
    obtain ⟨J,hJ,h2⟩ := hu.1
    refine ⟨K ∪ J,hK.union hJ,?_⟩
    rintro _ ⟨f,hf,k,hk,c,_,rfl⟩
    refine closure_minimal (fun x hx => ?_) (hK.union hJ).isClosed
    by_contra h
    have h₁ := image_eq_zero_of_notMem_tsupport (show x ∉ tsupport f from
      fun hx => h (Or.inl (h1 _ hf hx)))
    have h₂ := image_eq_zero_of_notMem_tsupport (show x ∉ tsupport k from
      fun hx => h (Or.inr (h2 _ hk hx)))
    exact hx (by simp [h₁,h₂])
  intro l
  obtain ⟨B,hB⟩ := hs.2 l
  obtain ⟨C,hC⟩ := hu.2 l
  refine ⟨B+3*C,?_⟩
  rintro _ ⟨f,hf,k,hk,c,hc,rfl⟩ x
  rw [show raw (f + c • k) = raw f + c • raw k from rfl,map_add,map_smul]
  change |(pw l (raw f) : E3 → ℝ) x + c * (pw l (raw k) : E3 → ℝ) x| ≤ _
  refine (abs_add_le _ _).trans (add_le_add (hB _ hf x) ?_)
  rw [abs_mul]; exact mul_le_mul hc (hC _ hk _) (abs_nonneg _) (by norm_num)

def scaleLines (Δ : ℝ) (f : Test) (K : Set ℝ) :=
  lines ((fun t => scale Δ t f) '' K) ((fun t => scale Δ t (tangent Δ f)) '' K)

lemma scaleLines_tests (Δ : ℝ) (hf : HasCompactSupport f) (hK : IsCompact K) :
    Tests (scaleLines Δ f K) :=
  (scale_tests Δ hf hK).lines (scale_tests Δ (direction_compact _ _ _ hf) hK)

lemma scaleLines_mem (Δ : ℝ) (f : Test) (ht : t ∈ K) (hh : |h| ≤ 3) :
    scale Δ t f + h • scale Δ t (tangent Δ f) ∈ scaleLines Δ f K :=
  ⟨_,Set.mem_image_of_mem _ ht,_,Set.mem_image_of_mem _ ht,h,hh,rfl⟩

lemma scaleLines_base (Δ : ℝ) (f : Test) (ht : t ∈ K) :
    scale Δ t f ∈ scaleLines Δ f K := by
  simpa only [zero_smul,add_zero] using scaleLines_mem Δ f ht (by norm_num : |(0:ℝ)| ≤ 3)

lemma deriv_error {F G H : ℝ → ℝ} (h1 : ∀ s, HasDerivAt F (G s) s)
    (h2 : ∀ s, HasDerivAt G (H s) s) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ s ∈ Metric.closedBall t 1, |H s| ≤ M) (hh : |h| ≤ 1) :
    |F (t+h) - (F t + h * G t)| ≤ M * h^2 := by
  let I := Metric.closedBall t |h|
  have ht : t ∈ I := Metric.mem_closedBall_self (abs_nonneg _)
  have hu : t+h ∈ I := Metric.mem_closedBall.mpr (by rw [Real.dist_eq,add_sub_cancel_left])
  have hi := convex_closedBall t |h|
  have hg (s) (hs : s ∈ I) : ‖G s - G t‖ ≤ M * |h| := by
    have h := hi.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (h2 x).hasDerivWithinAt) (fun x hx => hb x (Metric.closedBall_subset_closedBall hh hx))
        ht hs
    exact h.trans (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact hs) hM)
  have hd (s) : HasDerivAt (fun y => F y - y * G t) (G s - G t) s := by
    simpa using! (h1 s).sub ((hasDerivAt_id' s).mul_const (G t))
  have hz := hi.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hd x).hasDerivWithinAt) hg ht hu
  rw [Real.norm_eq_abs,Real.norm_eq_abs,add_sub_cancel_left,show
    F (t+h) - (t+h)*G t - (F t - t*G t) = F (t+h) - (F t + h * G t) by ring,
    mul_assoc,← sq,sq_abs] at hz
  exact hz

theorem scale_error (Δ t : ℝ) (hf : HasCompactSupport f) :
    ∃ M : ℝ, 0 < M ∧ ∀ h : ℝ, |h| ≤ 1 →
      Near (M*h^2) (scale Δ (t+h) f) (scale Δ t f + h • scale Δ t (tangent Δ f)) := by
  have hk := direction_compact Δ 1 0 hf
  have hj := direction_compact Δ 1 0 hk
  obtain ⟨_,M,hM,hb⟩ := (scale_tests Δ hj (isCompact_closedBall t 1)).bounds
  refine ⟨M,hM,fun h hh a ha x => ?_⟩
  rw [show raw (scale Δ t f + h • scale Δ t (tangent Δ f)) =
      raw (scale Δ t f) + h • raw (scale Δ t (tangent Δ f)) from rfl,map_add,map_smul]
  simp only [pa_wd]
  refine deriv_error (fun s => scale_deriv Δ s hf (wd a) x)
    (fun s => scale_deriv Δ s hk (wd a) x) hM.le (fun s hs => ?_) hh
  rw [← pa_wd]
  exact (hb _ (Set.mem_image_of_mem _ hs)).1.2.2 a ha x

end
end ConformalPhi4.Limit
