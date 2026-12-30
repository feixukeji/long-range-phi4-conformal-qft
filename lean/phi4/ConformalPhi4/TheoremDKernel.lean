import ConformalPhi4.TheoremDBand
import ConformalPhi4.TheoremDPeriodic

/-! Construction of the periodized bare Gaussian and the finite cutoff law. -/

open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff
noncomputable section
open Reveal

variable (D : DCutoff) (Δ : ℝ) {s a : ℝ}

def bump : Sm :=
  ⟨fun x => D.g (WithLp.toLp 2 x),D.smooth.comp (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff⟩

lemma bump_compact : Cs D.bump := by
  refine HasCompactSupport.intro (isCompact_closedBall 0 (1/2)) fun x hx => D.support _ ?_
  have hn : ‖x‖ ≤ ‖(WithLp.toLp 2 x : R3)‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => PiLp.norm_apply_le (WithLp.toLp 2 x : R3) i
  rw [Metric.mem_closedBall,dist_zero_right,not_le] at hx
  exact hx.trans_le hn

def patch (s a : ℝ) (p : ℝ × R3) : Sm := by
  classical
  exact if p ∈ strip s a 0 then
    shf (WithLp.ofLp p.2) (scl (p.1^(Δ+1)) p.1 D.bump) else 0

lemma pw_patch (s a : ℝ) (l : List (Fin 3)) (x : E3) (p : ℝ × R3) :
    (pw l (D.patch Δ s a p) : E3 → ℝ) x =
      (strip s a 0).indicator (fun q => (q.1^(Δ+1)*q.1^l.length) *
        (pw l D.bump : E3 → ℝ) (q.1 • (x - WithLp.ofLp q.2))) p := by
  unfold patch
  by_cases hp : p ∈ strip s a 0
  · rw [if_pos hp,indicator_of_mem hp,pw_shf,pw_scl,shf_apply,scl_apply]
  · rw [if_neg hp,indicator_of_notMem hp,map_zero]; rfl

lemma patch_eval (s a : ℝ) (x : R3) (p : ℝ × R3) :
    (D.patch Δ s a p : E3 → ℝ) (WithLp.ofLp x) =
      (strip s a 0).indicator (D.pulse Δ x) p := by
  have he := D.pw_patch Δ s a [] (WithLp.ofLp x) p
  simp only [pw_nil,List.length_nil,pow_zero,mul_one] at he
  exact he

lemma strip_pos {p : ℝ × R3} (hp : p ∈ strip s a 0) (i : Fin 3) :
    p.2 i ∈ Ico 0 a := by
  have h0 : shift a 0 = 0 := by ext; simp [shift]
  simpa only [h0,add_zero] using hp.2 i

lemma strip_finite (s a : ℝ) : volume (strip s a 0) ≠ ⊤ := by
  have hc := (isCompact_Icc (a := (0:E3)) (b := fun _ => a)).image (PiLp.continuous_toLp 2 _)
  refine ne_top_of_le_ne_top ((isCompact_Icc (a := s) (b := 1)).prod hc).measure_lt_top.ne
    (measure_mono (fun p hp => ?_))
  exact ⟨⟨hp.1.1.le,hp.1.2⟩,WithLp.ofLp p.2,
    ⟨fun i => (strip_pos hp i).1,fun i => (strip_pos hp i).2.le⟩,rfl⟩

theorem patch_dom (hs : 0 < s) (a : ℝ) :
    ∃ g, Dm volume (D.patch Δ s a) g := by
  have hb (l : List (Fin 3)) :
      ∃ C : ℝ, ∀ t ∈ Icc s 1, ‖t^(Δ+1) * t^l.length‖ ≤ C := by
    exact isCompact_Icc.exists_bound_of_continuousOn
      ((continuous_id.continuousOn.rpow_const
        (fun _ ht => Or.inl (hs.trans_le ht.1).ne')).mul (continuous_id.pow _).continuousOn)
  choose C hC using hb
  let b := fun l => C l * CD.supAbs (pw l D.bump)
  refine ⟨fun l => (strip s a 0).indicator (fun _ => b l),⟨?_,?_,?_⟩⟩
  · intro l x
    simp only [pw_patch]
    apply Measurable.indicator _ (measurable_strip _ _ _)
    have h := (sm_cont (pw l D.bump)).measurable
    have hf := (EuclideanSpace.equiv (Fin 3) ℝ).continuous.measurable
    exact (((measurable_fst.pow_const (Δ+1)).mul (measurable_fst.pow_const _))).mul
      (h.comp (measurable_fst.smul (measurable_const.sub (hf.comp measurable_snd))))
  · intro l
    exact memLp_indicator_const 2 (measurable_strip _ _ _) _ (Or.inr (strip_finite _ _))
  · intro l p x
    rw [pw_patch]
    by_cases hp : p ∈ strip s a 0
    · rw [indicator_of_mem hp,indicator_of_mem hp,abs_mul]
      have h := hC l p.1 ⟨hp.1.1.le,hp.1.2⟩
      rw [Real.norm_eq_abs] at h
      exact mul_le_mul h (CD.le_supAbs (pw_cpt D.bump_compact l) _) (abs_nonneg _)
        ((abs_nonneg _).trans h)
    · rw [indicator_of_notMem hp,indicator_of_notMem hp,abs_zero]

lemma patch_support (hs : 0 < s) (a : ℝ) (p : ℝ × R3) (x : E3)
    (hx : x ∉ Metric.closedBall (0:E3) (1/(2*s)+a)) : (D.patch Δ s a p : E3 → ℝ) x = 0 := by
  rw [D.patch_eval Δ s a (WithLp.toLp 2 x) p]
  by_cases hp : p ∈ strip s a 0
  · rw [indicator_of_mem hp]
    by_contra hn
    have h := D.pulse_support Δ hs hp.1.1.le hn
    apply hx
    rw [Metric.mem_closedBall,dist_zero_right]
    have ha := (strip_pos hp 0).1.trans (strip_pos hp 0).2.le
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    have hi := (PiLp.norm_apply_le ((WithLp.toLp 2 x : R3)-p.2) i).trans h
    change ‖x i - p.2 i‖ ≤ _ at hi
    rw [Real.norm_eq_abs] at hi ⊢
    obtain ⟨hu,hv⟩ := strip_pos hp i
    rw [abs_le] at hi ⊢
    constructor <;> linarith
  · exact indicator_of_notMem hp _


abbrev WhiteSpace := Lp ℝ 2 (volume : Measure (ℝ × R3))

theorem exists_patch_kernel (hs : 0 < s) (a : ℝ) :
    ∃ K : Kr WhiteSpace, ∀ x y : R3,
      ⟪K.k (WithLp.ofLp x), K.k (WithLp.ofLp y)⟫_ℝ =
        ∫ p in strip s a 0, D.pulse Δ x p * D.pulse Δ y p := by
  obtain ⟨g,hg⟩ := D.patch_dom Δ hs a
  refine ⟨hg.ker (isCompact_closedBall _ _) (D.patch_support Δ hs a),fun x y => ?_⟩
  rw [L2.inner_def, ← integral_indicator (measurable_strip s a 0)]
  change (∫ p, ⟪hg.L [] (WithLp.ofLp x) p,hg.L [] (WithLp.ofLp y) p⟫_ℝ) = _
  apply integral_congr_ae
  filter_upwards [hg.L_ae [] (WithLp.ofLp x),hg.L_ae [] (WithLp.ofLp y)] with p hx hy
  rw [hx,hy,pw_nil,D.patch_eval,D.patch_eval]
  by_cases hp : p ∈ strip s a 0 <;> simp [hp,mul_comm]

/-- All cutoff indices, including the empty band, have a smooth periodic Gaussian law. -/
theorem exists_gaussian {L : ℕ} (hL : 1 ≤ L) (M q : ℕ) :
    ∃ γ, D.Gaussian Δ L M q γ := by
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have hp := zero_lt_one.trans_le hl
  have hs : 0 < ((L:ℝ)^M)⁻¹ := by positivity
  have ha : 0 < side L M q := by unfold side; positivity
  obtain ⟨K,hK⟩ := D.exists_patch_kernel Δ hs (side L M q)
  have : SecondCountableTopology WhiteSpace := Lp.SecondCountableTopology
  obtain ⟨b,hb⟩ := ex_frame WhiteSpace
  let G : GF WhiteSpace := ⟨b,hb,K⟩
  refine ⟨_,gaussian_of_images G ha rfl (fun x y => ?_)⟩
  refine (tsum_congr fun z => ?_).trans (D.strip_pair Δ ha hs
    (inv_le_one_of_one_le₀ (one_le_pow₀ hl)) x y)
  exact hK (x+shift _ z) (y+shift _ z)

/-- Finite volume existence, with no criticality or small parameter assumptions. -/
theorem exists_cut {L : ℕ} (hL : 1 ≤ L) {g : ℝ} (hg : 0 < g) (m : ℝ) (N k q : ℕ) :
    ∃ ν, D.IsCut Δ g m L N k q ν := by
  obtain ⟨_,hγ⟩ := D.exists_gaussian Δ hL (N+k) q
  exact hγ.exists_cut hL hg m

theorem existsUnique_cut {L : ℕ} (hL : 1 ≤ L) {g : ℝ} (hg : 0 < g) (m : ℝ) (N k q : ℕ) :
    ∃! ν, D.IsCut Δ g m L N k q ν := by
  obtain ⟨ν,hν⟩ := D.exists_cut Δ hL hg m N k q
  exact ⟨ν,hν,fun _ hv => hv.unique hν⟩

end
end ConformalPhi4.Flow.FC.DCutoff
