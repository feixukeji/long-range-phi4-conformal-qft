import ConformalQFT.WightmanDenseEdge

/-! Uniqueness from a horizontal section, and the cyclic subspace of
the boundary field. All point products belong to this subspace. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1300000
variable {n : ℕ} {z : Points n}

lemma convex_upper : Convex ℝ upper := by
  intro a ha b hb s t hs ht h
  change timelike (imag _)
  rw [imag_add,imag_smul,imag_smul]
  rcases hs.eq_or_lt with h₀|h₀
  · rw [← h₀,zero_smul,zero_add,show t = 1 by linarith,one_smul]
    exact hb
  exact time_add (time_smul ha h₀) (forward_smul (time_forward hb) ht)

lemma convex_tube (n : ℕ) : Convex ℝ (tube n) := by
  intro a ha b hb s t hs ht h i j hij
  rw [Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,
    add_sub_add_comm,← smul_sub,← smul_sub]
  exact convex_upper (ha i j hij) (hb i j hij) hs ht h

lemma convex_buffer (n : ℕ) : Convex ℝ (buffer n 0) := by
  intro a ha b hb s t hs ht h
  obtain ⟨ha₁,ha₂⟩ := in_buffer.mp ha
  obtain ⟨hb₁,hb₂⟩ := in_buffer.mp hb
  exact in_buffer.mpr ⟨fun i => convex_upper (ha₁ i) (hb₁ i) hs ht h,
    convex_tube n ha₂ hb₂ hs ht h⟩

def ground (z : Points n) : Sites n := fun i => WithLp.toLp 2 (fun j => (z i j).re)
def rise (z : Points n) : Sites n := fun i => imag (z i)

lemma realSites_smul (s : ℝ) (x : Sites n) : realSites (s • x) = (s:ℂ) • realSites x := by
  ext; simp [realSites,realPt]

def vertical (z : Points n) (t : ℂ) :=
  plane Complex.I (ground z) + t • realSites (rise z - clock n)

lemma vertical_real (z : Points n) (t : ℝ) :
    vertical z t = plane Complex.I (ground z + t • (rise z-clock n)) := by
  rw [vertical,← realSites_smul,plane_eq,plane_eq]
  have he (x y : Sites n) : realSites (x+y) = realSites x + realSites y :=
    funext fun i => realPt_add (x i) (y i)
  rw [he,add_right_comm]

lemma vertical_end (z : Points n) : vertical z Complex.I = z := by
  funext i j
  simp only [vertical,plane_eq,realSites,realPt,ground,rise,imag,Function.comp_apply,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,PiLp.sub_apply,
    Complex.ofReal_sub]
  apply Complex.ext <;> simp

lemma vertical_mem (hz : z ∈ buffer n 0) {t : ℂ} (ht : t ∈ spine) :
    vertical z t ∈ buffer n 0 := by
  obtain ⟨s,hs,rfl⟩ := ht
  have h := convex_buffer n (plane_mem (ground z) (w := Complex.I) (by simp)) hz
    (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  refine Eq.mp (congrArg (· ∈ buffer n 0) ?_) h
  rw [show s • z = s • vertical z Complex.I by rw [vertical_end]]
  simp only [vertical]
  rw [smul_add,sub_smul,one_smul,← Complex.coe_smul s (Complex.I • _),smul_smul]
  abel

lemma horizontal_identity {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {F : Points n → H} (hf : AnalyticOnNhd ℂ F (buffer n 0))
    (he : ∀ x, F (plane Complex.I x) = 0) (hz : z ∈ buffer n 0) : F z = 0 := by
  have hd (t) : AnalyticAt ℂ (vertical z) t :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have h : Continuous (vertical z) := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨D,_,hc,hs,h₀,h₁⟩ := line_domain ((buffer_open n 0).preimage h)
    (fun _ ht => vertical_mem hz ht)
  have hF : AnalyticOnNhd ℂ (F ∘ vertical z) D := fun t ht => (hf _ (hs ht)).comp (hd t)
  have h' := identity_real hc h₀ hF (analyticOnNhd_const (v := (0:H)))
    (Eventually.of_forall fun t => by rw [zero_add,Function.comp_apply,vertical_real,he]) h₁
  simpa only [Function.comp_apply,vertical_end] using h'

variable {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : Word → H}

def cyclic (V : Word → H) := (Submodule.span ℂ (range (products V))).topologicalClosure

lemma cyclic_closed (V : Word → H) : IsClosed (cyclic V : Set H) := isClosed_closure

lemma products_mem (V : Word → H) (u : List Test) : products V u ∈ cyclic V :=
  (Submodule.le_topologicalClosure _)
    (Submodule.subset_span (mem_range_self (f := products V) u))

variable (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V) (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν) (hd : Δ ≤ 1)
include hi hc hv he hd

lemma packet_mem (hz : z ∈ buffer n 0) : packet V z ∈ cyclic V := by
  unfold cyclic
  rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal]
  intro v hv'
  have ho (u) := (Submodule.mem_orthogonal' _ v).mp hv' (products V u)
    (Submodule.subset_span (mem_range_self _))
  refine horizontal_identity (F := fun w => ⟪v,packet V w⟫_ℂ)
    (fun _ h => ((innerSL ℂ v).analyticAt _).comp (packet_analytic hi hc he hv hd n _ h))
    (fun x => ?_) hz
  exact raised_orthogonal hi hc hv he hd ho (w := Complex.I) (by simp [half]) x

lemma boundary_mem (f : Kernel n) : boundary V f ∈ cyclic V := by
  refine (cyclic_closed V).mem_of_tendsto (boundary_limit hi hc hv he hd f) ?_
  filter_upwards [Jet.near] with r hr
  change rayIntegral (raised V) f r ∈ cyclic V
  unfold cyclic rayIntegral
  rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal]
  intro v hv'
  rw [← integral_inner (raised_integrable hi hc hv he hd f (by simpa using hr.1))]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [inner_smul_right]
  have hm := packet_mem hi hc hv he hd (plane_mem (w := height r) x (by simpa using hr.1))
  unfold cyclic at hm
  rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal] at hm
  rw [raised,hm _ hv',mul_zero]
  rfl

end
end ConformalQFT.Spacetime.Wick
