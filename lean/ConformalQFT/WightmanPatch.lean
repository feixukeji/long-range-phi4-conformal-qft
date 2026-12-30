import ConformalQFT.WightmanLocalDerivative

/-! Uniform boundary limits on a compact patch. For a family with a
common polynomial bound, moving an additional height to zero commutes
with taking the distributional boundary value. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1250000
attribute [local instance] sites_haar
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {n p : ℕ} {K : Set (Sites n)} {C t : ℝ} {F : Points n → H}

abbrev PatchTest (K : Set (Sites n)) := {f : Kernel n // tsupport f ⊆ K}

def patchDeriv (K : Set (Sites n)) (f : PatchTest K) : PatchTest K :=
  ⟨boundaryDeriv (clock n) f.val,(boundaryDeriv_support _ _).trans f.property⟩

def patchValue (F : Points n → H) (f : PatchTest K) (t : ℝ) := pairAt F f.val t
def patchLimit (F : Points n → H) (f : PatchTest K) :=
  limUnder (𝓝[>] 0) (patchValue F f)

def controlled (F : Points n → H) (K : Set (Sites n)) (p : ℕ) (C : ℝ) :=
  ∀ t ∈ Ioc (0:ℝ) 1, ∀ x ∈ K, AnalyticAt ℂ F (plane (height t) x) ∧
    t^p * ‖F (plane (height t) x)‖ ≤ C

def patchBound (C : ℝ) (f : PatchTest K) := (∫ x, ‖f.val x‖)*C

lemma patch_compact (hK : IsCompact K) (f : PatchTest K) : HasCompactSupport f.val :=
  hK.of_isClosed_subset (isClosed_tsupport _) f.property

variable (hK : IsCompact K) (h : controlled F K p C)

omit [CompleteSpace H] in
include h in
lemma patch_bound (f : PatchTest K) (ht : t ∈ Ioc (0:ℝ) 1) :
    t^p * ‖patchValue F f t‖ ≤ patchBound C f := by
  have hp := ht.1
  have hb : ‖patchValue F f t‖ ≤ ∫ x, ‖f.val x‖ * (C/t^p) := by
    refine norm_integral_le_of_norm_le (f.val.integrable.norm.mul_const _) (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ K
    · rw [norm_smul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [le_div_iff₀' (by positivity)]
      exact (h _ ht _ hx).2
    simp [image_eq_zero_of_notMem_tsupport (mt (@f.property x) hx)]
  rw [← le_div_iff₀' (by positivity),patchBound]
  rwa [integral_mul_const,← mul_div_assoc] at hb

include hK h in
lemma patch_differential (f : PatchTest K) (ht : t ∈ Ioc (0:ℝ) 1) :
    HasDerivAt (patchValue F f) (patchValue F (patchDeriv K f) t) t :=
  compact_deriv (patch_compact hK f) (fun x hx => (h t ht x (f.property hx)).1)

include hK h in
lemma patch_limit (f : PatchTest K) :
    Tendsto (patchValue F f) (𝓝[>] 0) (𝓝 (patchLimit F f)) := by
  obtain ⟨a,ha,_⟩ := Jet.boundary (fun f _ ht => patch_differential hK h f ht)
    (fun f _ ht => patch_bound h f ht) f
  unfold patchLimit
  rw [ha.limUnder_eq]
  exact ha

def patchJet (p : ℕ) (F : Points n → H) (f : PatchTest K) :=
  Jet.correct (patchDeriv K) (patchValue F) p f

include hK h in
lemma patch_error (f : PatchTest K) (ht : t ∈ Ioc (0:ℝ) 1) :
    dist (patchJet p F f t) (patchLimit F f) ≤ patchBound C ((patchDeriv K)^[p+1] f)*t := by
  let D := patchDeriv K
  let B := patchBound C (D^[p+1] f)
  let g := patchJet p F f
  have hd (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) : DifferentiableAt ℝ g s ∧ ‖deriv g s‖ ≤ B := by
    have h' := Jet.correct_deriv (fun f _ ht => patch_differential hK h f ht) f hs p
    refine ⟨h'.differentiableAt,?_⟩
    unfold g patchJet
    rw [h'.deriv,norm_smul]
    exact (mul_le_mul_of_nonneg_right (Jet.coeff_norm hs.1 _) (norm_nonneg _)).trans
      (patch_bound h _ hs)
  have hlim : Tendsto g (𝓝[>] 0) (𝓝 (patchLimit F f)) := by
    have hs (j) : Tendsto (fun s => Jet.coeff (j+1) s • patchValue F (D^[j+1] f) s)
        (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (Jet.coeff (j+1)) := by unfold Jet.coeff; fun_prop
      have h' := (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.smul
        (patch_limit hK h (D^[j+1] f))
      simpa only [show Jet.coeff (j+1) 0 = 0 by simp [Jet.coeff],zero_smul] using h'
    have hh := (patch_limit hK h f).add (tendsto_finsetSum (Finset.range p) (fun i _ => hs i))
    rw [Finset.sum_const_zero,add_zero] at hh
    exact hh.congr fun s => (Jet.correct_split D (patchValue F) p f s).symm
  have h₁ : Tendsto (fun s => B*‖t-s‖) (𝓝[>] (0:ℝ)) (𝓝 (B*t)) := by
    simpa [abs_of_pos ht.1] using! ((continuous_const.mul (continuous_const.sub continuous_id).norm :
      Continuous (fun s => B*‖t-s‖)).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [dist_eq_norm]
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hlim).norm h₁ ?_
  exact Jet.near.mono fun _ hs =>
    (convex_Ioc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le (f := g)
      (fun u hu => (hd _ hu).1) (fun u hu => (hd _ hu).2) hs ht

include hK h in
lemma patch_exchange {ι : Type} {l : Filter ι} {G : ι → Points n → H}
    (hg : ∀ᶠ i in l, controlled (G i) K p C)
    (ht : ∀ t ∈ Ioc (0:ℝ) 1, ∀ f : PatchTest K,
      Tendsto (fun i => patchValue (G i) f t) l (𝓝 (patchValue F f t)))
    (f : PatchTest K) : Tendsto (fun i => patchLimit (G i) f) l (𝓝 (patchLimit F f)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let B := patchBound C ((patchDeriv K)^[p+1] f)
  have hB : Tendsto (fun s => B*s) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((continuous_id.tendsto (0:ℝ)).const_mul B).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨t,ht',hsmall⟩ := (Jet.near.and (hB.eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < ε/3)))).exists
  have h' : Tendsto (fun i => patchJet p (G i) f t) l (𝓝 (patchJet p F f t)) :=
    tendsto_finsetSum (Finset.range (p+1)) fun j _ =>
      (ht t ht' ((patchDeriv K)^[j] f)).const_smul (Jet.coeff j t)
  filter_upwards [hg,Metric.tendsto_nhds.mp h' (ε/3) (by positivity)] with i hi hi'
  have h₁ := (patch_error hK hi f ht').trans_lt hsmall
  have h₂ := (patch_error hK h f ht').trans_lt hsmall
  rw [dist_comm] at h₁
  exact (dist_triangle4 _ (patchJet p (G i) f t) (patchJet p F f t) _).trans_lt (by linarith)

end
end ConformalQFT.Spacetime.Wick
