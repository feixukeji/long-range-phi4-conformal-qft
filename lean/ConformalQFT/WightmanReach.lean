import ConformalQFT.WightmanDensity

/-! The real boundary approach lies in the same component of the common
chart as the original open set of point vectors. At height one the
connecting segments form a compact set; below that height we use the
normalized imaginary part. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
namespace ConformalQFT.Spacetime.Projective
open Wick
noncomputable section
set_option maxHeartbeats 1300000
attribute [local instance] cyclic_complete
variable {n : ℕ} {K : Set (Sites n)} {A : Motion} {z : Points n} {δ : ℝ}

def common (A : Motion) (n : ℕ) := {z ∈ buffer n 0 | valid (extend A) z ∧
  mapped (extend A) z ∈ buffer n 0}

lemma common_open (A : Motion) (n : ℕ) : IsOpen (common A n) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  exact inter_mem ((buffer_open n 0).mem_nhds hz.1)
    (inter_mem ((valid_open _ _).mem_nhds hz.2.1)
      ((mapped_analytic hz.2.1).continuousAt.eventually ((buffer_open n 0).mem_nhds hz.2.2)))

lemma common_eventually (hz : z ∈ buffer n 0) :
    ∀ᶠ p : Motion × Points n in 𝓝 (1,z), p.2 ∈ common p.1 n := by
  have h := joint_motion (continuousAt_fst (p := ((1:Motion),z)))
  have hv : valid (extend 1) z := fun i => by simp
  have h₁ : ∀ᶠ p : Motion × Points n in 𝓝 (1,z), valid (extend p.1) p.2 := by
    refine eventually_all.mpr fun i => ?_
    have hd := h.den ((continuous_apply i).comp continuous_snd).continuousAt
    exact ((Complex.continuous_re.tendsto _).comp hd.tendsto).eventually (lt_mem_nhds (hv i))
  exact (continuousAt_snd.eventually ((buffer_open n 0).mem_nhds hz)).and
    (h₁.and ((h.tuple continuousAt_snd hv).eventually
      ((buffer_open n 0).mem_nhds (show mapped (extend 1) z ∈ _ by simpa))))

def bridge (z : Points n) (x : Sites n) (u : ℝ) :=
  (1-u) • z + u • plane (height 1) x

lemma bridge_near (hK : IsCompact K) (hz : z ∈ buffer n 0) :
    ∀ᶠ A in 𝓝 (1:Motion), ∀ x ∈ K, ∀ u ∈ Icc (0:ℝ) 1, bridge z x u ∈ common A n := by
  let b (p : Sites n × ℝ) := bridge z p.1 p.2
  have hc : Continuous b := by unfold b bridge; fun_prop
  have h : ∀ᶠ A in 𝓝 (1:Motion), ∀ q ∈ K ×ˢ Icc (0:ℝ) 1, b q ∈ common A n := by
    refine (hK.prod isCompact_Icc).eventually_forall_of_forall_eventually fun p hp => ?_
    have h₁ : b p ∈ buffer n 0 := convex_buffer n hz (plane_mem _ (by simp))
      (sub_nonneg.mpr hp.2.2) hp.2.1 (sub_add_cancel ..)
    exact ((continuous_fst.prodMk (hc.comp continuous_snd)).tendsto (1,p)).eventually
      (common_eventually h₁)
  exact h.mono fun _ ha x hx t ht => ha (x,t) ⟨hx,ht⟩

lemma reachable {x : Sites n} (hr : regular A K) (hx : x ∈ K)
    (hb : ∀ u ∈ Icc (0:ℝ) 1, bridge z x u ∈ common A n)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    plane (height t) x ∈ connectedComponentIn (common A n) z := by
  let b := bridge z x
  let g (t) := plane (height t) x
  have hc : Continuous b := by unfold b bridge; fun_prop
  have hg : Continuous g := verticalPoint_cont.comp (continuous_id.prodMk continuous_const)
  have h₁ : b 1 = g 1 := by simp [b,g,bridge]
  have hs : IsPreconnected (b '' Icc 0 1 ∪ g '' Ioc 0 1) :=
    (isPreconnected_Icc.image b hc.continuousOn).union (g 1)
      ⟨1,right_mem_Icc.mpr zero_le_one,h₁⟩ ⟨1,right_mem_Ioc.mpr zero_lt_one,rfl⟩
      (isPreconnected_Ioc.image g hg.continuousOn)
  have h₀ : z ∈ b '' Icc 0 1 ∪ g '' Ioc 0 1 :=
    Or.inl ⟨0,left_mem_Icc.mpr zero_le_one,by simp [b,bridge]⟩
  refine hs.subset_connectedComponentIn h₀ ?_ (Or.inr ⟨t,ht,rfl⟩)
  rintro _ (⟨u,hu,rfl⟩|⟨r,hr',rfl⟩)
  · exact hb u hu
  exact ⟨plane_mem _ (by simpa using hr'.1),(hr r (Ioc_subset_Icc_self hr') x hx).1,
    hr.image_mem hx hr'⟩

variable {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : Word → H}
    (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V) (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν)
    (hd : Δ ≤ 1)
include hi hc hv he hd

lemma propagate {U : Operator V} {a : Points n}
    (ha : a ∈ core n δ) (hu : ∀ w ∈ core n δ, U (state V w) = transformed V Δ A w)
    (hz : z ∈ connectedComponentIn (common A n) a) :
    U (state V z) = transformed V Δ A z := by
  let D := connectedComponentIn (common A n) a
  have hD : D ⊆ common A n := connectedComponentIn_subset _ _
  have hm : a ∈ D := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨z,hz⟩)
  have h₁ : AnalyticOnNhd ℂ (fun w => U (state V w)) D := fun _ hw =>
    (U.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _).comp
      (state_analytic hi hc hv he hd n _ (hD hw).1)
  have h₂ : AnalyticOnNhd ℂ (transformed V Δ A) D := fun _ hw =>
    (multiplier_analytic Δ (hD hw).2.1).smul
      ((state_analytic hi hc hv he hd n _ (hD hw).2.2).comp (mapped_analytic (hD hw).2.1))
  exact h₁.eqOn_of_preconnected_of_eventuallyEq h₂ isPreconnected_connectedComponentIn hm
    (Filter.mem_of_superset ((core_open _ _).mem_nhds ha) (fun w hw => hu w hw)) hz

end
end ConformalQFT.Spacetime.Projective
